import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.FluoroGroup

/-!
# Proofs of the specs of the group "Perfluoro rule"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem Mol.FluoroLinked.symm : VeriMolSpec.Mol.FluoroLinked.symm := @VeriMol.Mol.FluoroLinked.symm

theorem Mol.FluoroLinked.trans : VeriMolSpec.Mol.FluoroLinked.trans :=
  @VeriMol.Mol.FluoroLinked.trans

theorem Mol.HasFluoroGroup.of_le : VeriMolSpec.Mol.HasFluoroGroup.of_le :=
  @VeriMol.Mol.HasFluoroGroup.of_le

end VeriMolProofs
