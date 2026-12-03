import Lean
open Lean

/-!
# SpecGraph: the dependency graph of the specs

Run from `SRC/LEAN`, after `lake build`:

    lake env lean --run ../TOOLS/SpecGraph.lean

It reads the elaborated declarations (not the text of the files) and writes
`SPEC/dependencies.json` and `SPEC/DEPENDENCIES.md`.

A spec is a `def <name> : Prop` in the namespace `VeriMolSpec`; its proof is
the theorem `VeriMolProofs.<name>`, typed by the spec. Each such proof is the
theorem of the ledger (namespace `VeriMol`) whose statement the spec is, or a
tuple of several of them for a spec that is their conjunction: the spec
*packages* those theorems. So the proof of spec A "uses the proof of spec B"
when the theorems that A packages use, directly or through helper lemmas that
no spec packages, a theorem that B packages. That is an edge A → B.

PRIMARY: no other spec's proof uses it (isolated specs too). SECONDARY: used
by another spec's proof. The tool also checks that every spec has exactly one
proof, and every proof packages at least one theorem of `VeriMol`.
-/

def proofRoot : Name := `VeriMol
def specNs : Name := `VeriMolSpec
def proofNs : Name := `VeriMolProofs
def codeNs : Name := `VeriMol
def ourRoots : List Name := [`VeriMolSpec, `VeriMolProofs, `VeriMol]

def ours (n : Name) : Bool := ourRoots.any (·.isPrefixOf n)

/-- Is `n` a spec: a definition of a `Prop` in `VeriMolSpec`? -/
def isSpec (env : Environment) (n : Name) : Bool :=
  specNs.isPrefixOf n &&
    match env.find? n with
    | some (.defnInfo v) => v.type.isProp
    | _ => false

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := proofRoot }] {} 0
  let consts := env.constants.toList
  -- specs, and their proofs (theorems in VeriMolProofs whose type is the spec constant)
  let specs := (consts.filter fun (n, _) => isSpec env n).map (·.1) |>.toArray.qsort (·.toString < ·.toString)
  let mut proofOf : NameMap Name := {}
  let mut problems : Array String := #[]
  for (n, ci) in consts do
    if let .thmInfo t := ci then
      if let .const s _ := t.type then
        if specNs.isPrefixOf s && proofNs.isPrefixOf n then
          if proofOf.contains s then problems := problems.push s!"{s} has more than one proof"
          proofOf := proofOf.insert s n
  -- what each spec packages: the theorems of VeriMol that its proof names
  let mut packages : NameMap (Array Name) := {}
  let mut ownerOf : NameMap Name := {}
  for s in specs do
    unless proofOf.contains s do
      problems := problems.push s!"{s} has no proof"
      continue
    let p := (proofOf.find? s).getD .anonymous
    let some (.thmInfo t) := env.find? p | continue
    let members := t.value.getUsedConstants.filter fun c =>
      codeNs.isPrefixOf c && !specNs.isPrefixOf c && !proofNs.isPrefixOf c &&
        (env.find? c matches some (.thmInfo _))
    if members.isEmpty then problems := problems.push s!"{p} packages no theorem of VeriMol"
    packages := packages.insert s members
    for m in members do
      if let some other := ownerOf.find? m then
        problems := problems.push s!"{m} is packaged by both {other} and {s}"
      ownerOf := ownerOf.insert m s
  unless problems.isEmpty do
    throw (IO.userError ("SpecGraph: " ++ "\n".intercalate problems.toList))
  -- edges
  let mut uses : NameMap (Array Name) := {}
  for s in specs do
    let members := (packages.find? s).getD #[]
    let mut seen : NameSet := {}
    let mut todo : List Name := members.toList.flatMap fun m =>
      ((env.find? m).map (·.getUsedConstantsAsSet.toList)).getD []
    let mut out : Array Name := #[]
    while !todo.isEmpty do
      let c := todo.head!
      todo := todo.tail!
      if seen.contains c || !ours c then continue
      seen := seen.insert c
      match ownerOf.find? c with
      | some t =>
        if t != s then
          unless out.contains t do out := out.push t
          continue                                   -- another spec's proof: an edge, stop here
        if let some ci := env.find? c then           -- one of the spec's own theorems: look inside
          todo := ci.getUsedConstantsAsSet.toList ++ todo
      | none =>
        if let some ci := env.find? c then           -- a helper: look inside
          todo := ci.getUsedConstantsAsSet.toList ++ todo
    uses := uses.insert s (out.qsort (·.toString < ·.toString))
  let usedBy (s : Name) : Array Name :=
    specs.filter fun a => ((uses.find? a).getD #[]).contains s
  let short (n : Name) : String := (n.replacePrefix specNs .anonymous).toString
  -- JSON
  let entries := specs.toList.map fun s =>
    let kind := if (usedBy s).isEmpty then "PRIMARY" else "SECONDARY"
    (short s, Json.mkObj [
      ("kind", Json.str kind),
      ("proof", Json.str ((proofOf.find? s).getD .anonymous).toString),
      ("packages", Json.arr (((packages.find? s).getD #[]).map (Json.str ·.toString))),
      ("uses", Json.arr (((uses.find? s).getD #[]).map (Json.str ∘ short))),
      ("used_by", Json.arr ((usedBy s).map (Json.str ∘ short)))])
  IO.FS.writeFile "SPEC/dependencies.json" ((Json.mkObj entries).pretty ++ "\n")
  -- Markdown
  let primary := specs.filter fun s => (usedBy s).isEmpty
  let secondary := specs.filter fun s => !(usedBy s).isEmpty
  let list (xs : Array Name) : String :=
    if xs.isEmpty then "—" else ", ".intercalate (xs.toList.map fun x => s!"`{short x}`")
  let mut md := "# Spec dependencies\n\n"
  md := md ++ "Generated by `SRC/TOOLS/SpecGraph.lean` from the elaborated proofs (run it from `SRC/LEAN` "
    ++ "with `lake env lean --run ../TOOLS/SpecGraph.lean`). A spec *uses* another when the theorems "
    ++ "that its proof packages use, directly or through helper lemmas that are no spec, a theorem "
    ++ "that the other packages.\n\n"
  md := md ++ s!"{specs.size} specs: {primary.size} PRIMARY (used by no other spec), "
    ++ s!"{secondary.size} SECONDARY.\n\n"
  md := md ++ "| Spec | Kind | Uses | Used by | Ledger theorems |\n|---|---|---|---|---|\n"
  for s in primary ++ secondary do
    let kind := if (usedBy s).isEmpty then "PRIMARY" else "SECONDARY"
    let members := (packages.find? s).getD #[]
    md := md ++ s!"| `{short s}` | {kind} | {list ((uses.find? s).getD #[])} | {list (usedBy s)} | "
      ++ ", ".intercalate (members.toList.map fun m => s!"`{m}`") ++ " |\n"
  IO.FS.writeFile "SPEC/DEPENDENCIES.md" md
  IO.println s!"{specs.size} specs: {primary.size} PRIMARY, {secondary.size} SECONDARY"
  for s in primary do IO.println s!"  PRIMARY    {short s}"
  for s in secondary do IO.println s!"  SECONDARY  {short s}  (used by {list (usedBy s)})"
