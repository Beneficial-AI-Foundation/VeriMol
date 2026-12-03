import CODE.VeriMol

/-!
# Rewriting (Correctness)

What `rewrite` and `plain` print: written texts read back as the same molecule graph, and are
stable.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
If `rewrite` (or `plain`) prints a text for some input, then giving it that printed text gets
exactly the same answer again.
-/
def run_rewrite_again : Prop :=
  ∀ (word original written : List Char) (_hword : word = "rewrite".toList ∨ word = "plain".toList) (_h : run [word, original] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }),
    run [word, written] = run [word, original]

/--PRIMARY SPEC
For two inputs that `rewrite` (or `plain`) both writes back, the two written texts are the same
exactly when the two inputs are read as exactly the same molecule.
-/
def run_rewrite_eq_iff : Prop :=
  ∀ (word t₁ t₂ w₁ w₂ : List Char) (_hword : word = "rewrite".toList ∨ word = "plain".toList) (_h₁ : run [word, t₁] = { stdout := w₁ ++ ['\n'], stderr := [], exitCode := 0 }) (_h₂ : run [word, t₂] = { stdout := w₂ ++ ['\n'], stderr := [], exitCode := 0 }),
    w₁ = w₂ ↔ read t₁ = read t₂

/--PRIMARY SPEC
For a text that is read as a molecule without 3D marks (no marks for mirror-image forms or for the
sides of a double bond), `rewrite` and `plain` always print a text, with one possible exception: the
error "more than 99 ring numbers are needed at the same time".
-/
def run_rewrite_of_read : Prop :=
  ∀ (word text : List Char) (mol : Mol) (_hword : word = "rewrite".toList ∨ word = "plain".toList) (_h : read text = .ok mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    (∃ written, run [word, text] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }) ∨
      run [word, text] =
        { stdout := [],
          stderr := "error: more than 99 ring numbers are needed at the same time\n".toList,
          exitCode := 1 }

end VeriMolSpec
