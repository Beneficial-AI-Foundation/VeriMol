import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Chosen
import PROOF.VeriMolProofs.Read
import PROOF.VeriMolProofs.Run
import PROOF.VeriMolProofs.Same
import PROOF.VeriMolProofs.Write

/-!
# Proofs of the specs of the group "Worked examples"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem read_examples : VeriMolSpec.read_examples :=
  ⟨@VeriMol.read_ethane,
   @VeriMol.read_acrylonitrile,
   @VeriMol.read_benzene,
   @VeriMol.read_salt,
   @VeriMol.read_heavyWater,
   @VeriMol.read_ammonium,
   @VeriMol.read_quadrupleBond⟩

theorem read_writtenOutSymbols : VeriMolSpec.read_writtenOutSymbols :=
  @VeriMol.read_writtenOutSymbols

theorem read_stereo_examples : VeriMolSpec.read_stereo_examples :=
  ⟨@VeriMol.read_alanine, @VeriMol.read_transDifluoroethene, @VeriMol.read_cisDifluoroethene⟩

theorem acetic_acid_examples : VeriMolSpec.acetic_acid_examples :=
  ⟨@VeriMol.run_aceticAcid,
   @VeriMol.writePlain_aceticAcid,
   @VeriMol.write_aceticAcid,
   @VeriMol.run_rewrite_aceticAcid,
   @VeriMol.run_plain_aceticAcid⟩

theorem refusal_examples : VeriMolSpec.refusal_examples :=
  ⟨@VeriMol.run_refusal_ringNeverClosed, @VeriMol.run_refusal_twoProblems⟩

theorem renumbering_examples : VeriMolSpec.renumbering_examples :=
  ⟨@VeriMol.ethanol_renumbered,
   @VeriMol.cyclohexane_not_renumbered,
   @VeriMol.alanine_renumbered,
   @VeriMol.alanine_not_mirrored⟩

theorem run_canonical_ethanol : VeriMolSpec.run_canonical_ethanol := @VeriMol.run_canonical_ethanol

theorem read_aceticAcid : VeriMolSpec.read_aceticAcid := @VeriMol.read_aceticAcid

end VeriMolProofs
