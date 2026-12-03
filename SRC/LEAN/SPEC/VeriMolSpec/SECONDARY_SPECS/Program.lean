import CODE.VeriMol

/-!
# Program

What the program answers, used by the statements about the command line.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
For a text that the reader reads, the program, given the text alone, prints the printed layout of
the molecule graph and ends with exit code 0.
-/
def run_read : Prop :=
  ∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol),
    run [text] = { stdout := mol.printed, stderr := [], exitCode := 0 }

/--SECONDARY SPEC
The printed layout shows the whole molecule graph: two graphs that are printed alike are equal.
-/
def Mol.printed_injective : Prop :=
  ∀ (m₁ m₂ : Mol) (_h : m₁.printed = m₂.printed),
    m₁ = m₂

/--SECONDARY SPEC
A text that the reader cannot read gets the reader's problem as the error line behind each of the
words rewrite, plain and canonical.
-/
def run_word_of_read_error : Prop :=
  ∀ (word text : List Char) (problem : Problem) (_hword : word = "rewrite".toList ∨ word = "plain".toList ∨ word = "canonical".toList) (_h : read text = .error problem),
    run [word, text]
      = { stdout := [], stderr := "error: ".toList ++ problem.text ++ ['\n'], exitCode := 1 }

/--SECONDARY SPEC
For a text that is read as a molecule graph, `canonical` answers with what the writer of the chosen
form gives for that graph: the text, or the writer's message as the error.
-/
def run_canonical : Prop :=
  ∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol),
    run ["canonical".toList, text] =
      match writeChosen mol with
      | .ok written => { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }
      | .error message =>
        { stdout := [], stderr := "error: ".toList ++ message ++ ['\n'], exitCode := 1 }

end VeriMolSpec
