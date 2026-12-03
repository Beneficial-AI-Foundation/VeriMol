import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Chosen

/-!
# Proofs of the specs of the group "Chosen form"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem Mol.chosenForm_least : VeriMolSpec.Mol.chosenForm_least := @VeriMol.Mol.chosenForm_least

theorem Mol.renumbered_chosenForm : VeriMolSpec.Mol.renumbered_chosenForm :=
  @VeriMol.Mol.renumbered_chosenForm

theorem Mol.chosenForm_wellFormed : VeriMolSpec.Mol.chosenForm_wellFormed :=
  @VeriMol.Mol.chosenForm_wellFormed

theorem Mol.eq_of_key_eq : VeriMolSpec.Mol.eq_of_key_eq := @VeriMol.Mol.eq_of_key_eq

theorem Mol.chosenForm_eq_of_renumbered : VeriMolSpec.Mol.chosenForm_eq_of_renumbered :=
  @VeriMol.Mol.chosenForm_eq_of_renumbered

theorem Mol.renumbered_iff_chosenForm_eq : VeriMolSpec.Mol.renumbered_iff_chosenForm_eq :=
  @VeriMol.Mol.renumbered_iff_chosenForm_eq

theorem Mol.chosenForm_chosenForm : VeriMolSpec.Mol.chosenForm_chosenForm :=
  @VeriMol.Mol.chosenForm_chosenForm

end VeriMolProofs
