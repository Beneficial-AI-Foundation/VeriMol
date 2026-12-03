import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.RingNumbers

/-!
# Proofs of the specs of the group "Ring numbers"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem Spelling.write_tooManyRingNumbers_sound : VeriMolSpec.Spelling.write_tooManyRingNumbers_sound :=
  @VeriMol.Spelling.write_tooManyRingNumbers_sound

theorem writePlain_ring_numbers : VeriMolSpec.writePlain_ring_numbers :=
  ⟨@VeriMol.writePlain_isOk_iff_ringNumbers, @VeriMol.writePlain_tooManyRingNumbers_iff⟩

theorem run_ring_numbers : VeriMolSpec.run_ring_numbers :=
  ⟨@VeriMol.run_rewrite_tooManyRingNumbers_iff, @VeriMol.run_plain_tooManyRingNumbers_iff⟩

end VeriMolProofs
