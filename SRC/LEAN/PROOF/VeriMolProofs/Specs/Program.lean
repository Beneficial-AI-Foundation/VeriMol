import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Printed
import PROOF.VeriMolProofs.Run

/-!
# Proofs of the specs of the group "Program"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem run_read : VeriMolSpec.run_read := @VeriMol.run_read

theorem Mol.printed_injective : VeriMolSpec.Mol.printed_injective := @VeriMol.Mol.printed_injective

theorem run_word_of_read_error : VeriMolSpec.run_word_of_read_error :=
  @VeriMol.run_word_of_read_error

theorem run_canonical : VeriMolSpec.run_canonical := @VeriMol.run_canonical

end VeriMolProofs
