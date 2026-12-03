import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Refusal
import PROOF.VeriMolProofs.Write

/-!
# Proofs of the specs of the group "Rewriting"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem run_rewrite_again : VeriMolSpec.run_rewrite_again := @VeriMol.run_rewrite_again

theorem run_rewrite_eq_iff : VeriMolSpec.run_rewrite_eq_iff := @VeriMol.run_rewrite_eq_iff

theorem run_rewrite_of_read : VeriMolSpec.run_rewrite_of_read := @VeriMol.run_rewrite_of_read

end VeriMolProofs
