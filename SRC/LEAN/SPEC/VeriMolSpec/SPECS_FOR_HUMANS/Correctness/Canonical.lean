import CODE.VeriMol

/-!
# Canonical text (Correctness)

What the command `canonical` prints: one text per molecule, whatever the order of the atoms in the
input.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
If `canonical` prints a text, reading that text gives the same molecule as the input, possibly with
its atoms numbered differently.
-/
def run_canonical_same_molecule : Prop :=
  ∀ (original written : List Char) (_h : run ["canonical".toList, original] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }),
    ∃ mol chosen, read original = .ok mol ∧ read written = .ok chosen ∧ mol.Renumbered chosen

/--PRIMARY SPEC
If `canonical` prints a text for one input, it prints that same text for a second input exactly when
the two are read as the same molecule, possibly with the atoms numbered differently.
-/
def run_canonical_eq_iff : Prop :=
  ∀ (t₁ t₂ written : List Char) (_h : run ["canonical".toList, t₁] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }),
    run ["canonical".toList, t₂] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 } ↔
      ∃ m₁ m₂, read t₁ = .ok m₁ ∧ read t₂ = .ok m₂ ∧ m₁.Renumbered m₂

/--PRIMARY SPEC
Giving `canonical` a text that it printed gets exactly the same answer again.
-/
def run_canonical_again : Prop :=
  ∀ (original written : List Char) (_h : run ["canonical".toList, original] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }),
    run ["canonical".toList, written] = run ["canonical".toList, original]

/--PRIMARY SPEC
A text that `canonical` prints comes back unchanged from `rewrite`.
-/
def run_rewrite_of_canonical : Prop :=
  ∀ (original written : List Char) (_h : run ["canonical".toList, original] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }),
    run ["rewrite".toList, written]
      = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }

/--PRIMARY SPEC
For a text that is read as a molecule without 3D marks, `canonical` prints a text or answers with
one of three errors, and nothing else: more than 1,000 atoms; too many numberings of the molecule
look alike for the search; or more than 99 ring numbers needed at once.
-/
def run_canonical_of_read : Prop :=
  ∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    (∃ written, run ["canonical".toList, text]
        = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }) ∨
      run ["canonical".toList, text]
        = { stdout := [],
            stderr := "error: the chosen form is not worked out: more than 1000 atoms\n".toList,
            exitCode := 1 } ∨
      run ["canonical".toList, text]
        = { stdout := [],
            stderr := ("error: the chosen form is not worked out: too many numberings of this "
              ++ "molecule look alike\n").toList,
            exitCode := 1 } ∨
      run ["canonical".toList, text]
        = { stdout := [],
            stderr := "error: more than 99 ring numbers are needed at the same time\n".toList,
            exitCode := 1 }

end VeriMolSpec
