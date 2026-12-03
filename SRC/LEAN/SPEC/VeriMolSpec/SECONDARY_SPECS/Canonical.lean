import CODE.VeriMol

/-!
# Canonical text

What the command `canonical` prints: one text per molecule, whatever the order of the atoms in the
input.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
If `canonical` prints a text, the input is read as a graph with a chosen form, the printed text is
what the writer gives for that chosen form, and reading it returns the chosen form.
-/
def run_canonical_is_chosenForm : Prop :=
  ∀ (original written : List Char) (_h : run ["canonical".toList, original] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }),
    ∃ mol chosen, read original = .ok mol ∧ mol.chosenForm = some chosen ∧
      write chosen = .ok written ∧ read written = .ok chosen

/--SECONDARY SPEC
Two texts that are read as the same molecule numbered differently get the same answer from
`canonical`.
-/
def run_canonical_of_renumbered : Prop :=
  ∀ (t₁ t₂ : List Char) (m₁ m₂ : Mol) (_h₁ : read t₁ = .ok m₁) (_h₂ : read t₂ = .ok m₂) (_h : m₁.Renumbered m₂),
    run ["canonical".toList, t₁] = run ["canonical".toList, t₂]

end VeriMolSpec
