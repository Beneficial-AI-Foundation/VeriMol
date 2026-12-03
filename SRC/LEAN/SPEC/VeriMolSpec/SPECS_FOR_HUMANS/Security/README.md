# Security

## What is proved here

`SafetyFilter.lean`: what the safety filter `filter perfluoro N` lets through.

- `run_filter_answers`: the program ends successfully for `filter perfluoro N` and a SMILES
  text exactly when the text is read as a molecule that is sound and has no perfluorinated group
  of N or more carbon atoms, and it then prints exactly that molecule.
- `filter_same_for_every_numbering`: writing the same molecule with its atoms in another order
  cannot change either of the filter's two questions.
- `known_compounds`: six compounds (PFOA, two branched forms of it, PFHxS, PFHxA, ibuprofen),
  each as one fixed SMILES text, get their known answers.

The theorems that these rest on (the checkers are right, the filter hands on exactly what passes)
are SECONDARY specs in `../../SECONDARY_SPECS/Filter.lean` and `../../SECONDARY_SPECS/Sound.lean`.

## Open obligations (wanted, not proved)

- **No network, no outside connections.** No theorem says that the program opens no connection.
  The program's only input and output is `CODE/Main.lean`, six lines that print the answer of
  `VeriMol.run`; the audit (`Audit.lean`, rule 4) checks on every build that `Main` mentions only
  the names on its allowed list (printing, flushing standard output, converting text) and that
  Core does no input or output at all (rule 3). That is a machine check of the code, not a proof.
- **That a compound which passes is harmless.** Never claimed. The rule is one example rule; a
  proof shows that the checker follows the rule, not that the rule is the right one (`CLAIMS.md`,
  "Not proven" under "The filter").
- **That a SMILES text is read as chemists read it.** Tested against RDKit and Open Babel
  (`SRC/reference/`), not proved. The filter's guarantee is about the molecule graph that the
  program reads from the text.
- **Other ways of writing a compound** than a renumbering of its atoms (for example with charges,
  or as another tautomer) are not covered by `filter_same_for_every_numbering`.
