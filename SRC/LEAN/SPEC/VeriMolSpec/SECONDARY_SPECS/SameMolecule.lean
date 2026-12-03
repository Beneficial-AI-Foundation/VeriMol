import CODE.VeriMol

/-!
# Same molecule, numbered differently

What "the same molecule, with its atoms numbered differently" means, and when two molecule graphs
are equal.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
Every molecule graph is itself numbered differently (with no change).
-/
def Mol.Renumbered.refl : Prop :=
  ∀ (m : Mol),
    m.Renumbered m

/--SECONDARY SPEC
If one graph is another numbered differently, the second is the first numbered differently.
-/
def Mol.Renumbered.symm : Prop :=
  ∀ {m₁ m₂ : Mol} (_h : m₁.Renumbered m₂),
    m₂.Renumbered m₁

/--SECONDARY SPEC
Renumbering twice is renumbering once.
-/
def Mol.Renumbered.trans : Prop :=
  ∀ {m₁ m₂ m₃ : Mol} (_h₁ : m₁.Renumbered m₂) (_h₂ : m₂.Renumbered m₃),
    m₁.Renumbered m₃

/--SECONDARY SPEC
Two well-formed graphs that are the same molecule with no atom renumbered are equal.
-/
def Mol.eq_of_renumberedBy_id : Prop :=
  ∀ {m₁ m₂ : Mol} (_w₁ : m₁.WellFormed) (_w₂ : m₂.WellFormed) (_h : Mol.RenumberedBy id id m₁ m₂),
    m₁ = m₂

end VeriMolSpec
