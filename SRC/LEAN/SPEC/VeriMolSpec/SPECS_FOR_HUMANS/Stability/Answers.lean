import CODE.VeriMol

/-!
# Every request gets an answer (Stability)

Whatever it is given, the program's logic answers in one of two fixed forms: success, or one error
line.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
Whatever it is given on the command line, the part of the program that works out the answer gives
one of two kinds of answer: success (exit code 0, nothing on the error output), or an error (exit
code 1, nothing on the normal output, and one line "error: " plus a message on the error output).
The last step, which only prints this answer, is not part of the statement.
-/
def run_succeeds_or_reports_error : Prop :=
  ∀ (args : List (List Char)),
    ((run args).exitCode = 0 ∧ (run args).stderr = []) ∨
      ((run args).exitCode = 1 ∧ (run args).stdout = [] ∧
        ∃ message, (run args).stderr = "error: ".toList ++ message ++ ['\n'])

end VeriMolSpec
