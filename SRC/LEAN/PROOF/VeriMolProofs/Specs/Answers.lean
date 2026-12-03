import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Run

/-!
# Proofs of the specs of the group "Every request gets an answer"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem run_succeeds_or_reports_error : VeriMolSpec.run_succeeds_or_reports_error :=
  @VeriMol.run_succeeds_or_reports_error

end VeriMolProofs
