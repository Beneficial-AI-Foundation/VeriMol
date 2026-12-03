import CODE.VeriMol

/-!
# Same molecule, numbered differently (Correctness)

What "the same molecule, with its atoms numbered differently" means, and when two molecule graphs
are equal.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
Two internally consistent molecules are "the same molecule with the atoms numbered differently"
exactly when the second is the first with its atoms put in a new order, using every atom number
exactly once.
-/
def Mol.renumbered_iff_arrange : Prop :=
  ∀ (m c : Mol) (_w : m.WellFormed) (_wc : c.WellFormed),
    m.Renumbered c ↔ ∃ order, order.Perm (List.range m.atoms.length) ∧ c = m.arrange order

/--PRIMARY SPEC
Two internally consistent molecules with the same atoms in the same order, and the same bonds and
the same 3D marks (each bond or mark present in one exactly when it is present in the other), are
exactly the same.
-/
def Mol.eq_of_sameFacts : Prop :=
  ∀ (first second : Mol) (_h₁ : first.WellFormed) (_h₂ : second.WellFormed) (_hatoms : first.atoms = second.atoms) (_hbonds : ∀ bond, bond ∈ first.bonds ↔ bond ∈ second.bonds) (_horientations : ∀ x, x ∈ first.orientations ↔ x ∈ second.orientations) (_hgeometries : ∀ x, x ∈ first.geometries ↔ x ∈ second.geometries),
    first = second

end VeriMolSpec
