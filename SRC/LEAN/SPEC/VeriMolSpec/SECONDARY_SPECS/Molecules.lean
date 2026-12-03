import CODE.VeriMol
import PROOF.VeriMolProofs.Molecule

/-!
# Molecules and canonical texts

Canonical texts and molecules (molecule graphs up to the numbering of their atoms) correspond one to
one.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).

This file imports `PROOF.VeriMolProofs.Molecule`, the one import of SPEC from PROOF
(`Audit.specFromProof` says why): the types `Molecule` and `CanonicalText` that these statements
speak of are defined with proofs.
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
A canonical text is the canonical text of a molecule exactly when it is read as that molecule.
-/
def Molecule.canonicalText_eq_some_iff : Prop :=
  ∀ (molecule : Molecule) (text : CanonicalText),
    molecule.canonicalText = some text ↔ text.molecule = molecule

/--SECONDARY SPEC
Two well-formed graphs give the same molecule exactly when one is the other numbered differently.
-/
def Molecule.of_eq_of_iff : Prop :=
  ∀ (m₁ m₂ : Mol) (w₁ : m₁.WellFormed) (w₂ : m₂.WellFormed),
    Molecule.of m₁ w₁ = Molecule.of m₂ w₂ ↔ m₁.Renumbered m₂

/--SECONDARY SPEC
The canonical text of a molecule is what the writer of `canonical` gives for any numbering of it.
-/
def Molecule.canonicalText_of : Prop :=
  ∀ (mol : Mol) (w : mol.WellFormed) (text : CanonicalText),
    (Molecule.of mol w).canonicalText = some text ↔ writeChosen mol = .ok text.1

/--SECONDARY SPEC
The molecule of a canonical text is the molecule of the graph that the reader returns for it.
-/
def CanonicalText.molecule_of : Prop :=
  ∀ (text : CanonicalText) (mol : Mol) (h : read text.1 = .ok mol),
    text.molecule = Molecule.of mol (VeriMol.read_wellFormed text.1 mol h)

end VeriMolSpec
