import CODE.VeriMol

/-!
# Writer

Reading undoes writing, and when the writer gives a text.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
If the writer with round brackets gives a text for a molecule graph, reading that text returns
exactly that graph.
-/
def read_write : Prop :=
  ∀ (mol : Mol) (text : List Char) (_h : write mol = .ok text),
    read text = .ok mol

/--SECONDARY SPEC
If the plain writer gives a text for a molecule graph, reading that text returns exactly that graph.
-/
def read_writePlain : Prop :=
  ∀ (mol : Mol) (text : List Char) (_h : writePlain mol = .ok text),
    read text = .ok mol

/--SECONDARY SPEC
If `rewrite` or `plain` prints a text, reading it gives the same molecule graph as reading the
original.
-/
def run_rewrite_same_mol : Prop :=
  ∀ (word original written : List Char) (_hword : word = "rewrite".toList ∨ word = "plain".toList) (_h : run [word, original] = { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }),
    ∃ mol, read original = .ok mol ∧ read written = .ok mol

/--SECONDARY SPEC
The writer with round brackets never gives two different molecule graphs the same text.
-/
def write_injective : Prop :=
  ∀ (m₁ m₂ : Mol) (text : List Char) (_h₁ : write m₁ = .ok text) (_h₂ : write m₂ = .ok text),
    m₁ = m₂

/--SECONDARY SPEC
Each writer gives a text exactly when the graph is well formed, every atom can be written, and its
two internal steps (choosing the double-bond marks and making the tokens) succeed.
-/
def Spelling.write_isOk_iff : Prop :=
  ∀ (spelling : Spelling) (mol : Mol),
    (∃ text, spelling.write mol = .ok text) ↔
      mol.WellFormed ∧ (∀ a ∈ mol.atoms, a.refusal = none) ∧
        ∃ marks tokens, chooseMarks mol = .ok marks ∧ spelling.tokens mol marks = .ok tokens

/--SECONDARY SPEC
For a molecule graph without stereo information that the reader returned, each writer gives a text
or the message about more than 99 ring numbers, and nothing else.
-/
def Spelling.write_of_read : Prop :=
  ∀ (spelling : Spelling) (text : List Char) (mol : Mol) (_h : read text = .ok mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    (∃ written, spelling.write mol = .ok written) ∨
      spelling.write mol = .error Message.tooManyRingNumbers

/--SECONDARY SPEC
For a graph without stereo information, each writer gives a text exactly when the graph is well
formed, every atom can be written, and at no atom more than 99 ring bonds are open.
-/
def Spelling.write_isOk_iff_ringNumbers : Prop :=
  ∀ (spelling : Spelling) (mol : Mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    (∃ text, spelling.write mol = .ok text) ↔
      mol.WellFormed ∧ (∀ a ∈ mol.atoms, a.refusal = none) ∧
      ∀ i, i < mol.atoms.length →
        (mol.bonds.filter fun bond =>
          decide (bond.a ≤ i ∧ i < bond.b)
            && ringBond (spelling.parents mol) bond).length ≤ 99

/--SECONDARY SPEC
For a graph without stereo information, each writer answers with the ring-number message exactly
when the graph is well formed, every atom can be written, and at some atom more than 99 ring bonds
are open.
-/
def Spelling.write_tooManyRingNumbers_iff : Prop :=
  ∀ (spelling : Spelling) (mol : Mol) (_horientations : mol.orientations = []) (_hgeometries : mol.geometries = []),
    spelling.write mol = .error Message.tooManyRingNumbers ↔
      mol.WellFormed ∧ (∀ a ∈ mol.atoms, a.refusal = none) ∧
      ∃ i, i < mol.atoms.length ∧
        99 < (mol.bonds.filter fun bond =>
          decide (bond.a ≤ i ∧ i < bond.b) && ringBond (spelling.parents mol) bond).length

end VeriMolSpec
