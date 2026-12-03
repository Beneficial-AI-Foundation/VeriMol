import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Filter
import PROOF.VeriMolProofs.FluoroGroup
import PROOF.VeriMolProofs.Run

/-!
# Proofs of the specs of the group "Filter"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem Mol.mem_fluoroGroupOf : VeriMolSpec.Mol.mem_fluoroGroupOf := @VeriMol.Mol.mem_fluoroGroupOf

theorem Mol.le_largestFluoroGroup_iff : VeriMolSpec.Mol.le_largestFluoroGroup_iff :=
  @VeriMol.Mol.le_largestFluoroGroup_iff

theorem Mol.hasNoFluoroGroup_iff : VeriMolSpec.Mol.hasNoFluoroGroup_iff :=
  @VeriMol.Mol.hasNoFluoroGroup_iff

theorem filter_eq_ok_iff : VeriMolSpec.filter_eq_ok_iff := @VeriMol.filter_eq_ok_iff

theorem filterPerfluoro_eq_ok_iff : VeriMolSpec.filterPerfluoro_eq_ok_iff :=
  @VeriMol.filterPerfluoro_eq_ok_iff

theorem run_filter : VeriMolSpec.run_filter := @VeriMol.run_filter

end VeriMolProofs
