import CODE.VeriMol

/-!
# Worked examples (Correctness)

Single texts with their exact answers, worked out by hand and checked by Lean.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

-- Packages the theorems of the ledger VeriMol.read_ethane, VeriMol.read_acrylonitrile, VeriMol.read_benzene, VeriMol.read_salt, VeriMol.read_heavyWater, VeriMol.read_ammonium, VeriMol.read_quadrupleBond.
/--PRIMARY SPEC
Seven texts are read as the molecules written out by hand in the statement (atoms, hydrogens,
charges, mass numbers and bonds): CC (ethane), C=CC#N (acrylonitrile), c1ccccc1 (benzene),
[Na+].[Cl-] (table salt), [2H]O[2H] (heavy water), [NH4+] (ammonium) and [Mo]$[Mo] (two molybdenum
atoms with a quadruple bond).
-/
def read_examples : Prop :=
  (read "CC".toList = .ok
    { atoms := [
        { element := .C, isotope := none, charge := 0, hydrogens := 3 },
        { element := .C, isotope := none, charge := 0, hydrogens := 3 } ],
      bonds := [
        { a := 0, b := 1, order := .single } ] }) ∧
  (read "C=CC#N".toList = .ok
    { atoms := [
        { element := .C, isotope := none, charge := 0, hydrogens := 2 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 0 },
        { element := .N, isotope := none, charge := 0, hydrogens := 0 } ],
      bonds := [
        { a := 0, b := 1, order := .double },
        { a := 1, b := 2, order := .single },
        { a := 2, b := 3, order := .triple } ] }) ∧
  (read "c1ccccc1".toList = .ok
    { atoms := [
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 } ],
      bonds := [
        { a := 0, b := 1, order := .aromatic },
        { a := 0, b := 5, order := .aromatic },
        { a := 1, b := 2, order := .aromatic },
        { a := 2, b := 3, order := .aromatic },
        { a := 3, b := 4, order := .aromatic },
        { a := 4, b := 5, order := .aromatic } ] }) ∧
  (read "[Na+].[Cl-]".toList = .ok
    { atoms := [
        { element := .Na, isotope := none, charge := 1, hydrogens := 0 },
        { element := .Cl, isotope := none, charge := -1, hydrogens := 0 } ],
      bonds := [] }) ∧
  (read "[2H]O[2H]".toList = .ok
    { atoms := [
        { element := .H, isotope := some 2, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 0 },
        { element := .H, isotope := some 2, charge := 0, hydrogens := 0 } ],
      bonds := [
        { a := 0, b := 1, order := .single },
        { a := 1, b := 2, order := .single } ] }) ∧
  (read "[NH4+]".toList = .ok
    { atoms := [
        { element := .N, isotope := none, charge := 1, hydrogens := 4 } ],
      bonds := [] }) ∧
  (read "[Mo]$[Mo]".toList = .ok
    { atoms := [
        { element := .Mo, isotope := none, charge := 0, hydrogens := 0 },
        { element := .Mo, isotope := none, charge := 0, hydrogens := 0 } ],
      bonds := [
        { a := 0, b := 1, order := .quadruple } ] })

/--PRIMARY SPEC
Writing out a bond symbol that may be left out changes nothing: C-C is read as exactly the same
molecule as CC, and c:1:c:c:c:c:c:1 as the same as c1ccccc1.
-/
def read_writtenOutSymbols : Prop :=
  read "C-C".toList = read "CC".toList ∧
    read "c:1:c:c:c:c:c:1".toList = read "c1ccccc1".toList

-- Packages the theorems of the ledger VeriMol.read_alanine, VeriMol.read_transDifluoroethene, VeriMol.read_cisDifluoroethene.
/--PRIMARY SPEC
Three texts with 3D marks are read as the molecules written out by hand: in N[C@@H](C)C(=O)O
(alanine) the central carbon atom is marked anticlockwise, in F/C=C/F the two fluorine atoms are on
opposite sides of the double bond, and in F/C=C\F on the same side.
-/
def read_stereo_examples : Prop :=
  (read "N[C@@H](C)C(=O)O".toList = .ok
    { atoms := [
        { element := .N, isotope := none, charge := 0, hydrogens := 2 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 3 },
        { element := .C, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 1 } ],
      bonds := [
        { a := 0, b := 1, order := .single },
        { a := 1, b := 2, order := .single },
        { a := 1, b := 3, order := .single },
        { a := 3, b := 4, order := .double },
        { a := 3, b := 5, order := .single } ],
      orientations := [
        { atom := 1, orientation := .anticlockwise } ],
      geometries := [] }) ∧
  (read "F/C=C/F".toList = .ok
    { atoms := [
        { element := .F, isotope := none, charge := 0, hydrogens := 0 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .F, isotope := none, charge := 0, hydrogens := 0 } ],
      bonds := [
        { a := 0, b := 1, order := .single },
        { a := 1, b := 2, order := .double },
        { a := 2, b := 3, order := .single } ],
      orientations := [],
      geometries := [
        { a := 1, b := 2, geometry := .oppositeSides } ] }) ∧
  (read "F/C=C\\F".toList = .ok
    { atoms := [
        { element := .F, isotope := none, charge := 0, hydrogens := 0 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .C, isotope := none, charge := 0, hydrogens := 1 },
        { element := .F, isotope := none, charge := 0, hydrogens := 0 } ],
      bonds := [
        { a := 0, b := 1, order := .single },
        { a := 1, b := 2, order := .double },
        { a := 2, b := 3, order := .single } ],
      orientations := [],
      geometries := [
        { a := 1, b := 2, geometry := .sameSide } ] })

-- Packages the theorems of the ledger VeriMol.run_aceticAcid, VeriMol.writePlain_aceticAcid, VeriMol.write_aceticAcid, VeriMol.run_rewrite_aceticAcid, VeriMol.run_plain_aceticAcid.
/--PRIMARY SPEC
For acetic acid, CC(=O)O: the program prints the molecule written out in the statement, the plain
writer gives [CH3]-[C]-1=[O].[OH]1 and the usual writer gives CC(=O)O for that molecule, and `plain`
and `rewrite` print exactly these texts.
-/
def acetic_acid_examples : Prop :=
  (run ["CC(=O)O".toList] =
    { stdout :=
        "{ atoms := [\n".toList
        ++ "    { element := .C, isotope := none, charge := 0, hydrogens := 3 },\n".toList
        ++ "    { element := .C, isotope := none, charge := 0, hydrogens := 0 },\n".toList
        ++ "    { element := .O, isotope := none, charge := 0, hydrogens := 0 },\n".toList
        ++ "    { element := .O, isotope := none, charge := 0, hydrogens := 1 } ],\n".toList
        ++ "  bonds := [\n".toList
        ++ "    { a := 0, b := 1, order := .single },\n".toList
        ++ "    { a := 1, b := 2, order := .double },\n".toList
        ++ "    { a := 1, b := 3, order := .single } ],\n".toList
        ++ "  orientations := [],\n".toList
        ++ "  geometries := [] }\n".toList,
      stderr := [], exitCode := 0 }) ∧
  (writePlain
    { atoms := [
        { element := .C, isotope := none, charge := 0, hydrogens := 3 },
        { element := .C, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 1 } ],
      bonds := [
        { a := 0, b := 1, order := .single },
        { a := 1, b := 2, order := .double },
        { a := 1, b := 3, order := .single } ] }
    = .ok "[CH3]-[C]-1=[O].[OH]1".toList) ∧
  (write
    { atoms := [
        { element := .C, isotope := none, charge := 0, hydrogens := 3 },
        { element := .C, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 0 },
        { element := .O, isotope := none, charge := 0, hydrogens := 1 } ],
      bonds := [
        { a := 0, b := 1, order := .single },
        { a := 1, b := 2, order := .double },
        { a := 1, b := 3, order := .single } ] }
    = .ok "CC(=O)O".toList) ∧
  (run ["rewrite".toList, "CC(=O)O".toList]
    = { stdout := "CC(=O)O\n".toList, stderr := [], exitCode := 0 }) ∧
  (run ["plain".toList, "CC(=O)O".toList]
    = { stdout := "[CH3]-[C]-1=[O].[OH]1\n".toList, stderr := [], exitCode := 0 })

-- Packages the theorems of the ledger VeriMol.run_refusal_ringNeverClosed, VeriMol.run_refusal_twoProblems.
/--PRIMARY SPEC
Two faulty texts are refused with exit code 1 and the expected message: C1CC with "position 1: ring
1 is opened but never closed", and CC(C))C(=O)[O-, which has two problems, with the one further
left, "position 5: ')' has no matching '('".
-/
def refusal_examples : Prop :=
  (run ["C1CC".toList]
    = { stdout := [],
        stderr := "error: position 1: ring 1 is opened but never closed\n".toList,
        exitCode := 1 }) ∧
  (run ["CC(C))C(=O)[O-".toList]
    = { stdout := [], stderr := "error: position 5: ')' has no matching '('\n".toList,
        exitCode := 1 })

-- Packages the theorems of the ledger VeriMol.ethanol_renumbered, VeriMol.cyclohexane_not_renumbered, VeriMol.alanine_renumbered, VeriMol.alanine_not_mirrored.
/--PRIMARY SPEC
CCO and OCC are read as different atom orders of the same molecule (ethanol), and so are
N[C@@H](C)C(=O)O and C[C@H](N)C(=O)O (alanine). C1CCCCC1 and C1CC1.C1CC1 have the same atoms and as
many bonds but are not the same molecule, and neither are N[C@@H](C)C(=O)O and its mirror image
N[C@H](C)C(=O)O.
-/
def renumbering_examples : Prop :=
  (∃ m₁ m₂, read "CCO".toList = .ok m₁ ∧ read "OCC".toList = .ok m₂ ∧
    m₁ ≠ m₂ ∧ m₁.Renumbered m₂) ∧
  (∃ m₁ m₂, read "C1CCCCC1".toList = .ok m₁ ∧ read "C1CC1.C1CC1".toList = .ok m₂ ∧
    m₁.atoms = m₂.atoms ∧ m₁.bonds.length = m₂.bonds.length ∧ ¬ m₁.Renumbered m₂) ∧
  (∃ m₁ m₂, read "N[C@@H](C)C(=O)O".toList = .ok m₁ ∧ read "C[C@H](N)C(=O)O".toList = .ok m₂ ∧
    m₁ ≠ m₂ ∧ m₁.Renumbered m₂) ∧
  (∃ m₁ m₂, read "N[C@@H](C)C(=O)O".toList = .ok m₁ ∧ read "N[C@H](C)C(=O)O".toList = .ok m₂ ∧
    m₁.atoms = m₂.atoms ∧ m₁.bonds = m₂.bonds ∧ ¬ m₁.Renumbered m₂)

/--PRIMARY SPEC
`canonical` prints CCO both for OCC and for CCO.
-/
def run_canonical_ethanol : Prop :=
  run ["canonical".toList, "OCC".toList]
      = { stdout := "CCO\n".toList, stderr := [], exitCode := 0 } ∧
    run ["canonical".toList, "CCO".toList]
      = { stdout := "CCO\n".toList, stderr := [], exitCode := 0 }

end VeriMolSpec
