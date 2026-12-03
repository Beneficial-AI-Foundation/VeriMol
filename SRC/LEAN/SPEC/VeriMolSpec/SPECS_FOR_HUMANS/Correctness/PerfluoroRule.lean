import CODE.VeriMol
import SPEC.VeriMolSpec.Definitions.FluoroGroup

/-!
# Perfluoro rule (Correctness)

Properties of the rule "no perfluorinated group of N or more carbon atoms" itself, without any
program.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
In the rule about perfluorinated groups, "linked" works both ways: if one atom of a molecule is
linked to another, the second is linked to the first.
-/
def Mol.FluoroLinked.symm : Prop :=
  ∀ {m : Mol} {a c : Nat} (_h : m.FluoroLinked a c),
    m.FluoroLinked c a

end VeriMolSpec
