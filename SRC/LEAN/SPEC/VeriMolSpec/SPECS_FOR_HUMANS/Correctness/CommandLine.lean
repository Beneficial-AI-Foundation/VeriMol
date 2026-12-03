import CODE.VeriMol

/-!
# Command line (Correctness)

What the program answers for each form of command-line arguments, in terms of the reader, the
writers and the filter.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
Two SMILES texts that are both read successfully get the same output from the program, each given
alone, exactly when they are read as exactly the same molecule, atom for atom in the same order.
-/
def run_eq_iff : Prop :=
  ∀ (t₁ t₂ : List Char) (m₁ m₂ : Mol) (_h₁ : read t₁ = .ok m₁) (_h₂ : read t₂ = .ok m₂),
    run [t₁] = run [t₂] ↔ m₁ = m₂

/--PRIMARY SPEC
If the program, given one text alone, succeeds, then the text was read as a molecule, and what the
program printed is that molecule, in the program's printout format.
-/
def read_of_run : Prop :=
  ∀ (text : List Char) (_h : (run [text]).exitCode = 0),
    ∃ mol, read text = .ok mol ∧
      run [text] = { stdout := mol.printed, stderr := [], exitCode := 0 }

/--PRIMARY SPEC
A text that cannot be read as a molecule, and is not one of the words rewrite, plain and canonical,
gets the reader's own description of what is wrong as the error line, with exit code 1 and nothing
on the normal output.
-/
def run_of_read_error : Prop :=
  ∀ (text : List Char) (problem : Problem) (_hword : ¬ (text = "rewrite".toList ∨ text = "plain".toList ∨ text = "canonical".toList)) (_h : read text = .error problem),
    run [text]
      = { stdout := [], stderr := "error: ".toList ++ problem.text ++ ['\n'], exitCode := 1 }

/--PRIMARY SPEC
Arguments that are none of the accepted forms (one text that is not one of the words rewrite, plain
and canonical; one of these three words followed by a text; or the words filter perfluoro followed
by a valid number and a text) get the fixed message that lists the accepted forms, with exit code 1
and nothing on the normal output.
-/
def run_usage : Prop :=
  ∀ (args : List (List Char)) (_hone : ∀ text, args = [text] → text = "rewrite".toList ∨ text = "plain".toList ∨ text = "canonical".toList) (_htwo : ∀ word text, args = [word, text] → ¬ (word = "rewrite".toList ∨ word = "plain".toList ∨ word = "canonical".toList)) (_hfour : ∀ size text, args = ["filter".toList, "perfluoro".toList, size, text] → groupSize? size = none),
    run args =
      { stdout := [],
        stderr := ("error: expected a SMILES text, or one of the words rewrite, plain and "
          ++ "canonical followed by a SMILES text, or the words filter perfluoro followed by "
          ++ "a number from 1 on and a SMILES text\n").toList,
        exitCode := 1 }

-- Packages the theorems of the ledger VeriMol.run_rewrite, VeriMol.run_plain.
/--PRIMARY SPEC
For a text that is read as a molecule, `rewrite` and `plain` answer with what the program's writer
gives for that molecule (in the usual form with round brackets, or in the plain form): the written
text and a line break with exit code 0, or the writer's error message with exit code 1.
-/
def run_rewrite_plain : Prop :=
  (∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol),
    run ["rewrite".toList, text] =
      match write mol with
      | .ok written => { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }
      | .error message =>
        { stdout := [], stderr := "error: ".toList ++ message ++ ['\n'], exitCode := 1 }) ∧
  (∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol),
    run ["plain".toList, text] =
      match writePlain mol with
      | .ok written => { stdout := written ++ ['\n'], stderr := [], exitCode := 0 }
      | .error message =>
        { stdout := [], stderr := "error: ".toList ++ message ++ ['\n'], exitCode := 1 })

/--PRIMARY SPEC
The number N in `filter perfluoro N` is accepted exactly when it is written with one or more of the
digits 0 to 9 and nothing else, and its value is not 0; N is then that value, read as an ordinary
decimal number.
-/
def groupSize?_eq_some_iff : Prop :=
  ∀ (text : List Char) (n : Nat),
    groupSize? text = some n ↔
      text ≠ [] ∧ (∀ c ∈ text, c.isDigit = true) ∧ Nat.ofDigitChars 10 text 0 = n ∧ n ≠ 0

end VeriMolSpec
