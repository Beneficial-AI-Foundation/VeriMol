import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Chosen
import PROOF.VeriMolProofs.Same

/-!
# Proofs of the specs of the group "Same molecule, numbered differently"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem Mol.renumbered_iff_arrange : VeriMolSpec.Mol.renumbered_iff_arrange :=
  @VeriMol.Mol.renumbered_iff_arrange

theorem Mol.eq_of_sameFacts : VeriMolSpec.Mol.eq_of_sameFacts := @VeriMol.Mol.eq_of_sameFacts

theorem Mol.Renumbered.refl : VeriMolSpec.Mol.Renumbered.refl := @VeriMol.Mol.Renumbered.refl

theorem Mol.Renumbered.symm : VeriMolSpec.Mol.Renumbered.symm := @VeriMol.Mol.Renumbered.symm

theorem Mol.Renumbered.trans : VeriMolSpec.Mol.Renumbered.trans := @VeriMol.Mol.Renumbered.trans

theorem Mol.eq_of_renumberedBy_id : VeriMolSpec.Mol.eq_of_renumberedBy_id :=
  @VeriMol.Mol.eq_of_renumberedBy_id

end VeriMolProofs
