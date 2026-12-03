import CODE.VeriMol

/-!
# Reader

Facts about the reader that other proofs use.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
For every element, reading its symbol gives that element back.
-/
def Element.ofSymbol?_symbol : Prop :=
  ∀ (e : Element),
    Element.ofSymbol? e.symbol = some e

/--SECONDARY SPEC
For every list of tokens that can be spelled, cutting the spelled text into tokens again gives the
same list, without a problem.
-/
def cut_spell : Prop :=
  ∀ (tokens : List Token) (text : List Char) (_h : spell tokens = some text),
    (cut text).problem = none ∧ (cut text).tokens.map Placed.token = tokens

/--SECONDARY SPEC
Every molecule graph that the reader returns is well formed.
-/
def read_wellFormed : Prop :=
  ∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol),
    mol.WellFormed

/--SECONDARY SPEC
A molecule graph that the reader returns has no atom that the writer refuses.
-/
def read_no_refusal : Prop :=
  ∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol),
    ∀ a ∈ mol.atoms, a.refusal = none

end VeriMolSpec
