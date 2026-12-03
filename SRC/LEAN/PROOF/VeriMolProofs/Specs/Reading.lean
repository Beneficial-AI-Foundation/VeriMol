import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Read

/-!
# Proofs of the specs of the group "Reading SMILES"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem read_atoms : VeriMolSpec.read_atoms := @VeriMol.read_atoms

end VeriMolProofs
