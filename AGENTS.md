# Conventions for changes to VeriMol

These rules keep the repository in the layout that VeriApps and VeriLib expect. `CLAIMS.md` has the
nine rules of the project itself (rule 9: the ledger, `SRC/LEAN/Audit/Ledger.lean`); both apply.

- Layout: SRC/LEAN is the Lake project with CODE (implementation), SPEC (statements) and PROOF
  (proofs). CODE imports neither SPEC nor PROOF; SPEC imports CODE only. The one exception is
  `Audit.specFromProof`: the two SPEC files about `Molecule`/`CanonicalText` import
  `PROOF.VeriMolProofs.Molecule`, because those types are defined with proofs.
- Every guarantee is `def <name> : Prop` in SPEC with a `/--PRIMARY SPEC` or `/--SECONDARY SPEC`
  English description, and exactly one `theorem <name> : VeriMolSpec.<name>` in PROOF (namespace
  `VeriMolProofs`, files `SRC/LEAN/PROOF/VeriMolProofs/Specs/`). That theorem is the theorem of the
  ledger whose statement the spec is (`:= @VeriMol.<name>`), or a tuple of them for a spec that is
  their conjunction; the statement of the spec is copied from the ledger theorem, never changed.
- PRIMARY = a root of the spec dependency graph (no other spec's proof uses it; isolated specs too):
  SRC/LEAN/SPEC/VeriMolSpec/SPECS_FOR_HUMANS/<Security|Privacy|Stability|Correctness>/<Group>.lean.
  SECONDARY = used by another spec's proof: SRC/LEAN/SPEC/VeriMolSpec/SECONDARY_SPECS/<Group>.lean.
  Regenerate the graph (SRC/TOOLS/SpecGraph.lean, run from SRC/LEAN with
  `lake env lean --run ../TOOLS/SpecGraph.lean`) after changing proofs, and reclassify.
- Each category folder has a README saying what is proved and what is not (open obligations).
- specs.csv at the repository root lists every PRIMARY spec (Folder, Topic, plain-language
  description, Lean name), ordered Security, Privacy, Stability, Correctness. The docstrings and
  specs.csv say the same thing. Regenerate it whenever specs change
  (`python3 SRC/TOOLS/make_specs_csv.py`; `--check` compares).
- Never weaken a statement to make it provable; never describe a guarantee as proved without a
  checked proof; no sorry/admit; only the axioms propext, Classical.choice, Quot.sound.
- veriapps-build.toml builds offline from pinned [[source]] files only; no URLs, no downloads.
