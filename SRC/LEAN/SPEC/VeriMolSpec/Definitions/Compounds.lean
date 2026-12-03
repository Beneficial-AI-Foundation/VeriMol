import CODE.VeriMol.Read

/-!
# What a statement about one known compound says

The six statements about known compounds (CLAIMS.md, "Known compounds") say
of one SMILES that the reader reads it and that its `Mol` has a property.
This file holds that form as a definition, so that the statements can be
written without the proofs. It stood in `PROOF/VeriMolProofs/Compounds.lean`
before; its name and its content are unchanged.
-/

namespace VeriMol

/-- The SMILES is read as a `Mol`, and that `Mol` has the property `P`. A
SMILES that the reader does not read has no property. -/
def SmilesHas (smiles : String) (P : Mol → Prop) : Prop :=
  ∃ m, read smiles.toList = .ok m ∧ P m

end VeriMol
