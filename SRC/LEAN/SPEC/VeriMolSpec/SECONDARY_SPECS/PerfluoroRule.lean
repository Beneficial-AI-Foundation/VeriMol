import CODE.VeriMol
import SPEC.VeriMolSpec.Definitions.FluoroGroup

/-!
# Perfluoro rule

Properties of the rule "no perfluorinated group of N or more carbon atoms" itself, without any
program.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
Carbon atoms linked to a third one are linked to each other.
-/
def Mol.FluoroLinked.trans : Prop :=
  ∀ {m : Mol} {a b c : Nat} (_h₁ : m.FluoroLinked a b) (_h₂ : m.FluoroLinked b c),
    m.FluoroLinked a c

/--SECONDARY SPEC
A perfluorinated group of at least N carbon atoms is one of at least K, for every K up to N.
-/
def Mol.HasFluoroGroup.of_le : Prop :=
  ∀ {m : Mol} {k n : Nat} (_hkn : k ≤ n) (_h : m.HasFluoroGroup n),
    m.HasFluoroGroup k

end VeriMolSpec
