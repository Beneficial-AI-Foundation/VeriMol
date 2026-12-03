import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Molecule

/-!
# Proofs of the specs of the group "Molecules and canonical texts"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem CanonicalText.molecule_injective : VeriMolSpec.CanonicalText.molecule_injective :=
  @VeriMol.CanonicalText.molecule_injective

theorem isCanonicalText_iff_run : VeriMolSpec.isCanonicalText_iff_run :=
  @VeriMol.isCanonicalText_iff_run

theorem Molecule.canonicalText_eq_some_iff : VeriMolSpec.Molecule.canonicalText_eq_some_iff :=
  @VeriMol.Molecule.canonicalText_eq_some_iff

theorem Molecule.of_eq_of_iff : VeriMolSpec.Molecule.of_eq_of_iff := @VeriMol.Molecule.of_eq_of_iff

theorem Molecule.canonicalText_of : VeriMolSpec.Molecule.canonicalText_of :=
  @VeriMol.Molecule.canonicalText_of

theorem CanonicalText.molecule_of : VeriMolSpec.CanonicalText.molecule_of :=
  @VeriMol.CanonicalText.molecule_of

end VeriMolProofs
