import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Compounds
import PROOF.VeriMolProofs.Filter
import PROOF.VeriMolProofs.FluoroGroup
import PROOF.VeriMolProofs.Sound

/-!
# Proofs of the specs of the group "Safety filter"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem run_filter_answers : VeriMolSpec.run_filter_answers :=
  ⟨@VeriMol.run_filter_eq_iff, @VeriMol.run_filter_exitCode_iff⟩

theorem filter_same_for_every_numbering : VeriMolSpec.filter_same_for_every_numbering :=
  ⟨@VeriMol.Mol.Renumbered.sound_iff, @VeriMol.Mol.Renumbered.noFluoroGroup_iff⟩

theorem known_compounds : VeriMolSpec.known_compounds :=
  ⟨@VeriMol.pfoa_largestGroup,
   @VeriMol.isoPFOA_largestGroup,
   @VeriMol.tertButylPFOA_largestGroup,
   @VeriMol.pfhxs_largestGroup,
   @VeriMol.pfhxa_largestGroup,
   @VeriMol.ibuprofen_noFluoroGroup⟩

end VeriMolProofs
