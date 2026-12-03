import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Refusal
import PROOF.VeriMolProofs.RingNumbers
import PROOF.VeriMolProofs.RoundTrip
import PROOF.VeriMolProofs.Spelled
import PROOF.VeriMolProofs.Write

/-!
# Proofs of the specs of the group "Writer"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem read_write : VeriMolSpec.read_write := @VeriMol.read_write

theorem read_writePlain : VeriMolSpec.read_writePlain := @VeriMol.read_writePlain

theorem run_rewrite_same_mol : VeriMolSpec.run_rewrite_same_mol := @VeriMol.run_rewrite_same_mol

theorem write_injective : VeriMolSpec.write_injective := @VeriMol.write_injective

theorem Spelling.write_isOk_iff : VeriMolSpec.Spelling.write_isOk_iff :=
  @VeriMol.Spelling.write_isOk_iff

theorem Spelling.write_of_read : VeriMolSpec.Spelling.write_of_read :=
  @VeriMol.Spelling.write_of_read

theorem Spelling.write_isOk_iff_ringNumbers : VeriMolSpec.Spelling.write_isOk_iff_ringNumbers :=
  @VeriMol.Spelling.write_isOk_iff_ringNumbers

theorem Spelling.write_tooManyRingNumbers_iff : VeriMolSpec.Spelling.write_tooManyRingNumbers_iff :=
  @VeriMol.Spelling.write_tooManyRingNumbers_iff

end VeriMolProofs
