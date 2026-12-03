import CODE.VeriMol

/-!
# Ring numbers (Correctness)

The one reason why the writer can refuse a readable molecule without stereo information: more than
99 ring numbers would be needed at the same time.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
When either way of writing refuses a molecule because more than 99 ring numbers (the digits that
close rings in a SMILES text) would be needed, the refusal is justified: the molecule is internally
consistent, every atom can be written, and at some atom more than 99 ring bonds would be open at the
same time.
-/
def Spelling.write_tooManyRingNumbers_sound : Prop :=
  ∀ (spelling : Spelling) (mol : Mol) (_h : spelling.write mol = .error Message.tooManyRingNumbers),
    mol.WellFormed ∧ (∀ a ∈ mol.atoms, a.refusal = none) ∧
      ∃ i, i < mol.atoms.length ∧
        99 < (mol.bonds.filter fun bond =>
          decide (bond.a ≤ i ∧ i < bond.b) && ringBond (spelling.parents mol) bond).length

-- Packages the theorems of the ledger VeriMol.writePlain_isOk_iff_ringNumbers, VeriMol.writePlain_tooManyRingNumbers_iff.
/--PRIMARY SPEC
For a molecule without 3D marks, the plain writer gives a text exactly when the molecule is
internally consistent, every atom can be written, and at no atom more than 99 ring bonds (bonds
between atoms that are not next to each other in the atom order) are open at once. It answers with
the ring-number message exactly when the first two hold and at some atom more than 99 are open.
-/
def writePlain_ring_numbers : Prop :=
  (∀ (mol : Mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    (∃ text, writePlain mol = .ok text) ↔
      mol.WellFormed ∧ (∀ a ∈ mol.atoms, a.refusal = none) ∧
      ∀ i, i < mol.atoms.length →
        (mol.bonds.filter fun bond =>
          decide (bond.a ≤ i ∧ i < bond.b ∧ bond.b ≠ bond.a + 1)).length ≤ 99) ∧
  (∀ (mol : Mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    writePlain mol = .error Message.tooManyRingNumbers ↔
      mol.WellFormed ∧ (∀ a ∈ mol.atoms, a.refusal = none) ∧
      ∃ i, i < mol.atoms.length ∧
        99 < (mol.bonds.filter fun bond =>
          decide (bond.a ≤ i ∧ i < bond.b ∧ bond.b ≠ bond.a + 1)).length)

-- Packages the theorems of the ledger VeriMol.run_rewrite_tooManyRingNumbers_iff, VeriMol.run_plain_tooManyRingNumbers_iff.
/--PRIMARY SPEC
For a text that is read as a molecule without 3D marks, `rewrite` and `plain` answer with the error
about more than 99 ring numbers exactly when, counting the bonds that their way of writing marks
with ring numbers, more than 99 would be open at the same atom.
-/
def run_ring_numbers : Prop :=
  (∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    run ["rewrite".toList, text] = Output.error Message.tooManyRingNumbers ↔
      ∃ i, i < mol.atoms.length ∧
        99 < (mol.bonds.filter fun bond =>
          decide (bond.a ≤ i ∧ i < bond.b)
            && ringBond (Spelling.brackets.parents mol) bond).length) ∧
  (∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    run ["plain".toList, text] = Output.error Message.tooManyRingNumbers ↔
      ∃ i, i < mol.atoms.length ∧
        99 < (mol.bonds.filter fun bond =>
          decide (bond.a ≤ i ∧ i < bond.b ∧ bond.b ≠ bond.a + 1)).length)

end VeriMolSpec
