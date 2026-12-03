import CODE.VeriMol
import SPEC.VeriMolSpec.Definitions.Sound
import SPEC.VeriMolSpec.Definitions.FluoroGroup
import SPEC.VeriMolSpec.Definitions.Compounds

/-!
# Safety filter (Security)

What the filter `filter perfluoro N` lets through, and that its answer cannot be changed by writing
the same molecule with its atoms in another order. Known compounds get their known answers.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

-- Packages the theorems of the ledger VeriMol.run_filter_eq_iff, VeriMol.run_filter_exitCode_iff.
/--PRIMARY SPEC
When the program is asked `filter perfluoro N` about a SMILES text (a line of text that describes a
molecule), with N a whole number of at least 1 written in digits, it succeeds exactly when the text
is read as a molecule that passes the basic chemistry check and has no perfluorinated group
("forever chemical" part) of N or more carbon atoms. It then prints that molecule, with exit code 0
and no error, and it ends with exit code 0 for no other text.
-/
def run_filter_answers : Prop :=
  (∀ (size text : List Char) (n : Nat) (_hsize : groupSize? size = some n) (m : Mol),
    run ["filter".toList, "perfluoro".toList, size, text]
        = { stdout := m.printed, stderr := [], exitCode := 0 }
      ↔ read text = .ok m ∧ m.Sound ∧ m.NoFluoroGroup n) ∧
  (∀ (size text : List Char) (n : Nat) (_hsize : groupSize? size = some n),
    (run ["filter".toList, "perfluoro".toList, size, text]).exitCode = 0
      ↔ ∃ m, read text = .ok m ∧ m.Sound ∧ m.NoFluoroGroup n)

-- Packages the theorems of the ledger VeriMol.Mol.Renumbered.sound_iff, VeriMol.Mol.Renumbered.noFluoroGroup_iff.
/--PRIMARY SPEC
Listing the atoms of a molecule in another order cannot change the filter's answer: for two
internally consistent descriptions of the same molecule that differ only in the order of the atoms,
both pass the basic chemistry check or neither does, and, for every N, both have a perfluorinated
group of N or more carbon atoms or neither has.
-/
def filter_same_for_every_numbering : Prop :=
  (∀ {m₁ m₂ : Mol} (_w₁ : m₁.WellFormed) (_w₂ : m₂.WellFormed) (_h : m₁.Renumbered m₂),
    m₁.Sound ↔ m₂.Sound) ∧
  (∀ {m₁ m₂ : Mol} (_w₁ : m₁.WellFormed) (_w₂ : m₂.WellFormed) (_h : m₁.Renumbered m₂) (n : Nat),
    m₁.NoFluoroGroup n ↔ m₂.NoFluoroGroup n)

-- Packages the theorems of the ledger VeriMol.pfoa_largestGroup, VeriMol.isoPFOA_largestGroup, VeriMol.tertButylPFOA_largestGroup, VeriMol.pfhxs_largestGroup, VeriMol.pfhxa_largestGroup, VeriMol.ibuprofen_noFluoroGroup.
/--PRIMARY SPEC
Six known compounds, each written as one fixed SMILES text, get their known answers: each is read
and passes the basic chemistry check; the largest perfluorinated group has exactly 7 carbon atoms in
PFOA and in two branched forms of it, exactly 6 in PFHxS and exactly 5 in PFHxA; and ibuprofen has
no perfluorinated group at all.
-/
def known_compounds : Prop :=
  (SmilesHas "OC(=O)C(F)(F)C(F)(F)C(F)(F)C(F)(F)C(F)(F)C(F)(F)C(F)(F)F"
    (fun m => m.Sound ∧ m.HasFluoroGroup 7 ∧ m.NoFluoroGroup 8)) ∧
  (SmilesHas "OC(=O)C(F)(F)C(F)(F)C(F)(F)C(F)(F)C(F)(C(F)(F)F)C(F)(F)F"
    (fun m => m.Sound ∧ m.HasFluoroGroup 7 ∧ m.NoFluoroGroup 8)) ∧
  (SmilesHas "OC(=O)C(F)(F)C(F)(F)C(F)(F)C(C(F)(F)F)(C(F)(F)F)C(F)(F)F"
    (fun m => m.Sound ∧ m.HasFluoroGroup 7 ∧ m.NoFluoroGroup 8)) ∧
  (SmilesHas "OS(=O)(=O)C(F)(F)C(F)(F)C(F)(F)C(F)(F)C(F)(F)C(F)(F)F"
    (fun m => m.Sound ∧ m.HasFluoroGroup 6 ∧ m.NoFluoroGroup 7)) ∧
  (SmilesHas "OC(=O)C(F)(F)C(F)(F)C(F)(F)C(F)(F)C(F)(F)F"
    (fun m => m.Sound ∧ m.HasFluoroGroup 5 ∧ m.NoFluoroGroup 6)) ∧
  (SmilesHas "CC(C)Cc1ccc(cc1)C(C)C(=O)O"
    (fun m => m.Sound ∧ m.NoFluoroGroup 1))

end VeriMolSpec
