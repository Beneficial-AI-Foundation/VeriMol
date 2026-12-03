import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Sound

/-!
# Proofs of the specs of the group "Sound"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem Mol.isSound_iff : VeriMolSpec.Mol.isSound_iff := @VeriMol.Mol.isSound_iff

end VeriMolProofs
