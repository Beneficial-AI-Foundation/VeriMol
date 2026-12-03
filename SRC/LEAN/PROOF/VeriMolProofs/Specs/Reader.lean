import SPEC.VeriMolSpec
import PROOF.VeriMolProofs.Element
import PROOF.VeriMolProofs.Read
import PROOF.VeriMolProofs.Refusal
import PROOF.VeriMolProofs.Spell

/-!
# Proofs of the specs of the group "Reader"

Each theorem has the name of its spec in `VeriMolSpec` and is typed by it. It is proved by the
theorems of the ledger (Audit/Ledger.lean) that the spec packages; their statements are the
statement of the spec, so Lean accepts them as they are.
-/

namespace VeriMolProofs

theorem Element.ofSymbol?_symbol : VeriMolSpec.Element.ofSymbol?_symbol :=
  @VeriMol.Element.ofSymbol?_symbol

theorem cut_spell : VeriMolSpec.cut_spell := @VeriMol.cut_spell

theorem read_wellFormed : VeriMolSpec.read_wellFormed := @VeriMol.read_wellFormed

theorem read_no_refusal : VeriMolSpec.read_no_refusal := @VeriMol.read_no_refusal

end VeriMolProofs
