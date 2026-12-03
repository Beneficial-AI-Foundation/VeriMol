import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Printed
import PROOF.VeriMolProofs.Run

/-!
# Proofs of the specs of the group "Command line"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem run_eq_iff : VeriMolSpec.run_eq_iff := @VeriMol.run_eq_iff

theorem read_of_run : VeriMolSpec.read_of_run := @VeriMol.read_of_run

theorem run_of_read_error : VeriMolSpec.run_of_read_error := @VeriMol.run_of_read_error

theorem run_usage : VeriMolSpec.run_usage := @VeriMol.run_usage

theorem run_rewrite_plain : VeriMolSpec.run_rewrite_plain :=
  ⟨@VeriMol.run_rewrite, @VeriMol.run_plain⟩

theorem groupSize?_eq_some_iff : VeriMolSpec.groupSize?_eq_some_iff :=
  @VeriMol.groupSize?_eq_some_iff

end VeriMolProofs
