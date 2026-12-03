import CODE.VeriMol
import SPEC.VeriMolSpec.Definitions.Sound

/-!
# Sound

The basic chemistry check and its checker.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
The program's checker says yes exactly when a molecule graph is sound (passes the basic chemistry
check).
-/
def Mol.isSound_iff : Prop :=
  ∀ (m : Mol),
    m.isSound = true ↔ m.Sound

end VeriMolSpec
