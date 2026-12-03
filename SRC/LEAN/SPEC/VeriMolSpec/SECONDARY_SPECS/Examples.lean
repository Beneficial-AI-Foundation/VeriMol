import CODE.VeriMol

/-!
# Worked examples

Single texts with their exact answers, worked out by hand and checked by Lean.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
CC(=O)O (acetic acid) is read as the molecule graph written out by hand in the statement.
-/
def read_aceticAcid : Prop :=
  read "CC(=O)O".toList = .ok
    { atoms := [
        { element := .C, isotope := none, charge := 0, hydrogens := 3 },
        { element := .C, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 1 } ],
      bonds := [
        { a := 0, b := 1, order := .single },
        { a := 1, b := 2, order := .double },
        { a := 1, b := 3, order := .single } ] }

end VeriMolSpec
