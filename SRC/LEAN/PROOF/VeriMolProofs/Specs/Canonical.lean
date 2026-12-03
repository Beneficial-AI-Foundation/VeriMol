import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Chosen

/-!
# Proofs of the specs of the group "Canonical text"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem run_canonical_same_molecule : VeriMolSpec.run_canonical_same_molecule :=
  @VeriMol.run_canonical_same_molecule

theorem run_canonical_eq_iff : VeriMolSpec.run_canonical_eq_iff := @VeriMol.run_canonical_eq_iff

theorem run_canonical_again : VeriMolSpec.run_canonical_again := @VeriMol.run_canonical_again

theorem run_rewrite_of_canonical : VeriMolSpec.run_rewrite_of_canonical :=
  @VeriMol.run_rewrite_of_canonical

theorem run_canonical_of_read : VeriMolSpec.run_canonical_of_read := @VeriMol.run_canonical_of_read

theorem run_canonical_is_chosenForm : VeriMolSpec.run_canonical_is_chosenForm :=
  @VeriMol.run_canonical_is_chosenForm

theorem run_canonical_of_renumbered : VeriMolSpec.run_canonical_of_renumbered :=
  @VeriMol.run_canonical_of_renumbered

end VeriMolProofs
