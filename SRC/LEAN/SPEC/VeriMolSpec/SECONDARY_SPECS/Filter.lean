import CODE.VeriMol
import SPEC.VeriMolSpec.Definitions.FluoroGroup
import SPEC.VeriMolSpec.Definitions.Sound

/-!
# Filter

The filter and the checker of the rule.

These are SECONDARY specs: the proof of another spec uses them (SRC/LEAN/SPEC/DEPENDENCIES.md). Each
is proved by the theorem of the same name in namespace `VeriMolProofs` (PROOF/VeriMolProofs/Specs/).
-/

namespace VeriMolSpec

open VeriMol

/--SECONDARY SPEC
The program's search returns, for a carbon atom, exactly the atoms linked to it.
-/
def Mol.mem_fluoroGroupOf : Prop :=
  ∀ (m : Mol) (a c : Nat),
    c ∈ m.fluoroGroupOf a ↔ m.FluoroLinked a c

/--SECONDARY SPEC
A graph has a perfluorinated group of at least N carbon atoms exactly when N is at most the size the
program computes for its largest group.
-/
def Mol.le_largestFluoroGroup_iff : Prop :=
  ∀ (m : Mol) (n : Nat),
    n ≤ m.largestFluoroGroup ↔ m.HasFluoroGroup n

/--SECONDARY SPEC
The checker of the rule says yes exactly when the graph has no perfluorinated group of N or more
carbon atoms.
-/
def Mol.hasNoFluoroGroup_iff : Prop :=
  ∀ (m : Mol) (n : Nat),
    m.hasNoFluoroGroup n = true ↔ m.NoFluoroGroup n

/--SECONDARY SPEC
For any rule whose checker is right on sound graphs, the filter hands on a graph exactly when the
reader gives it for the text, it is sound, and the rule holds.
-/
def filter_eq_ok_iff : Prop :=
  ∀ {allows : Mol → Bool} {Rule : Mol → Prop} (refusal : Mol → List Char) (_right : ∀ m, m.Sound → (allows m = true ↔ Rule m)) (text : List Char) (m : Mol),
    filter allows refusal text = .ok m ↔ read text = .ok m ∧ m.Sound ∧ Rule m

/--SECONDARY SPEC
The perfluoro filter hands on a graph exactly when the reader gives it for the text, it is sound,
and it has no perfluorinated group of N or more carbon atoms.
-/
def filterPerfluoro_eq_ok_iff : Prop :=
  ∀ (n : Nat) (text : List Char) (m : Mol),
    filterPerfluoro n text = .ok m ↔ read text = .ok m ∧ m.Sound ∧ m.NoFluoroGroup n

/--SECONDARY SPEC
Behind `filter perfluoro N`, with a valid N, the program answers with what the filter gives: the
printed graph, or the reason for the refusal as the error.
-/
def run_filter : Prop :=
  ∀ (size text : List Char) (n : Nat) (_hsize : groupSize? size = some n),
    run ["filter".toList, "perfluoro".toList, size, text] =
      match filterPerfluoro n text with
      | .ok mol => { stdout := mol.printed, stderr := [], exitCode := 0 }
      | .error reason =>
        { stdout := [], stderr := "error: ".toList ++ reason ++ ['\n'], exitCode := 1 }

end VeriMolSpec
