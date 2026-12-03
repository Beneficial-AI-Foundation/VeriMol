import CODE.VeriMol
import PROOF.VeriMolProofs.Molecule

/-!
# Molecules and canonical texts (Correctness)

Canonical texts and molecules (molecule graphs up to the numbering of their atoms) correspond one to
one.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.

This file imports `PROOF.VeriMolProofs.Molecule`, the one import of SPEC from PROOF
(`Audit.specFromProof` says why): the types `Molecule` and `CanonicalText` that these statements
speak of are defined with proofs.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
Two standard texts (texts that `canonical` can give for some molecule) that stand for the same
molecule, whatever the numbering of its atoms, are the same text.
-/
def CanonicalText.molecule_injective : Prop :=
  Function.Injective CanonicalText.molecule

/--PRIMARY SPEC
A text is a standard text (one that `canonical` can give for some molecule) exactly when
`canonical`, given that text, prints it back unchanged and succeeds.
-/
def isCanonicalText_iff_run : Prop :=
  ∀ (text : List Char),
    IsCanonicalText text ↔
      run ["canonical".toList, text]
        = { stdout := text ++ ['\n'], stderr := [], exitCode := 0 }

end VeriMolSpec
