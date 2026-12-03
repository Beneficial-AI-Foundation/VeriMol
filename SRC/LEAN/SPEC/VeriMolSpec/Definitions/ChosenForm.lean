import CODE.VeriMol.Chosen

/-!
# The order in which the chosen form is the least (CLAIMS.md, theorem 25)

The statement that the chosen form of a `Mol` has the least key compares two
`Mol`s by their keys. This file holds that comparison as a definition, so
that the statement can be written without the proofs. It stood in
`PROOF/VeriMolProofs/Chosen.lean` before; its name and its content are
unchanged.
-/

namespace VeriMol

/-- `c` comes no later than `c'`: the key of `c` is not greater than the key
of `c'`, in Lean's own order of lists, which compares two keys entry by entry
from the front, and two entries number by number. -/
def Mol.noLaterThan (c c' : Mol) : Prop :=
  c.key ≤ c'.key

end VeriMol
