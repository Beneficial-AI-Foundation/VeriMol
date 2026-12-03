import CODE.VeriMol
import SPEC.VeriMolSpec.Definitions.ChosenForm

/-!
# Chosen form (Correctness)

The chosen (canonical) numbering of a molecule graph is the least one.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
When the program finds the chosen (standard) numbering of an internally consistent molecule, that
numbering comes first, in the program's documented sort order, among all internally consistent
numberings of the same molecule.
-/
def Mol.chosenForm_least : Prop :=
  ∀ (m c : Mol) (_w : m.WellFormed) (_h : m.chosenForm = some c) (other : Mol) (_wother : other.WellFormed) (_hother : m.Renumbered other),
    c.noLaterThan other

end VeriMolSpec
