import CODE.VeriMol

/-!
# Reading SMILES (Correctness)

What the reader builds from a SMILES text.

These are PRIMARY specs: no other spec's proof uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each is
proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/),
from the theorems of the ledger that it lists.
-/

namespace VeriMolSpec

open VeriMol

/--PRIMARY SPEC
When a SMILES text is read, the molecule has one atom for each atom written in the text, in the same
order, with the element, mass number and charge written there. Its number of hydrogen atoms is the
one written in square brackets, or, for an atom written without brackets, what the program's own
rule for unwritten hydrogens gives for the bonds that the atom has.
-/
def read_atoms : Prop :=
  ∀ (text : List Char) (mol : Mol) (_h : read text = .ok mol),
    mol.atoms =
      ((cut text).tokens.filterMap fun placed =>
        match placed.token with
        | .atom written => some written
        | _ => none).mapIdx fun number written =>
          { element := written.element
            isotope := written.isotope
            charge := written.charge
            hydrogens :=
              match written.hydrogens with
              | some hydrogens => hydrogens
              | none =>
                bareHydrogens written.element written.aromatic (bondSum mol.bonds number) }

end VeriMolSpec
