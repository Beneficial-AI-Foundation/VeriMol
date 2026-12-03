import CODE.VeriMol

/-!
# Chosen form

The chosen (canonical) numbering of a molecule graph is the least one.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
The chosen form of a well-formed graph is the same molecule, numbered differently.
-/
def Mol.renumbered_chosenForm : Prop :=
  ∀ (m c : Mol) (_w : m.WellFormed) (_h : m.chosenForm = some c),
    m.Renumbered c

/--SECONDARY SPEC
The chosen form of a well-formed graph is well formed.
-/
def Mol.chosenForm_wellFormed : Prop :=
  ∀ (m c : Mol) (_w : m.WellFormed) (_h : m.chosenForm = some c),
    c.WellFormed

/--SECONDARY SPEC
Two well-formed graphs with the same key are equal.
-/
def Mol.eq_of_key_eq : Prop :=
  ∀ {c c' : Mol} (_w : c.WellFormed) (_w' : c'.WellFormed) (_h : c.key = c'.key),
    c = c'

/--SECONDARY SPEC
Two well-formed graphs that are the same molecule numbered differently have the same chosen form, or
the search gives up for both.
-/
def Mol.chosenForm_eq_of_renumbered : Prop :=
  ∀ (m₁ m₂ : Mol) (_w₁ : m₁.WellFormed) (_w₂ : m₂.WellFormed) (_h : m₁.Renumbered m₂),
    m₁.chosenForm = m₂.chosenForm

/--SECONDARY SPEC
For a well-formed graph with a chosen form, another well-formed graph is the same molecule numbered
differently exactly when it has that same chosen form.
-/
def Mol.renumbered_iff_chosenForm_eq : Prop :=
  ∀ (m₁ m₂ c : Mol) (_w₁ : m₁.WellFormed) (_w₂ : m₂.WellFormed) (_h : m₁.chosenForm = some c),
    m₁.Renumbered m₂ ↔ m₂.chosenForm = some c

/--SECONDARY SPEC
The chosen form of the chosen form of a well-formed graph is itself.
-/
def Mol.chosenForm_chosenForm : Prop :=
  ∀ (m c : Mol) (_w : m.WellFormed) (_h : m.chosenForm = some c),
    c.chosenForm = some c

end VeriMolSpec
