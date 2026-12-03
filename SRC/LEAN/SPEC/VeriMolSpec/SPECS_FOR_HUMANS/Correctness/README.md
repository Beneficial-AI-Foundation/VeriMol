# Correctness

## What is proved here

| File | What it says |
|---|---|
| `CommandLine.lean` | what the program answers for each form of arguments |
| `Reading.lean` | which atoms the reader builds from a SMILES text |
| `Rewriting.lean` | `rewrite` and `plain` are stable and tell molecule graphs apart |
| `RingNumbers.lean` | the only refusal for a readable molecule without stereo information: more than 99 ring numbers at once |
| `SameMolecule.lean` | what "the same molecule, numbered differently" means |
| `ChosenForm.lean` | the chosen (canonical) numbering is the least one |
| `Canonical.lean` | `canonical` prints one text per molecule |
| `Molecules.lean` | molecules and canonical texts correspond one to one |
| `PerfluoroRule.lean` | "linked" in the perfluoro rule works both ways |
| `Examples.lean` | single texts with their exact answers |

The specs that these proofs use are SECONDARY, in `../../SECONDARY_SPECS/`.

## Open obligations (wanted, not proved)

These are the "Not proven" items of `CLAIMS.md`, where each is explained:

- That the printed layout is the one that `SPEC.md`, section 7, describes (one example only).
- That the first problem of a faulty text is the one that is reported (one example only).
- Which bonds the molecule graph of a text has, unless one of the two writers produced the text;
  and that the reader agrees with the OpenSMILES document or with RDKit (tested, not proved).
- That the reader gives the stereo facts of `SPEC.md`, section 12.2, beyond three examples.
- That a written text has the form that `SPEC.md`, sections 9 and 12.3, gives it; which atom is the
  parent of which in other words than the writer's; when a molecule graph with stereo facts gets a
  text.
- For which molecules the search for the chosen form gives up, and so which molecules have a
  canonical text.
- That a "molecule" of `Molecules.lean` (a molecule graph up to the numbering of its atoms) is
  what a chemist calls one molecule.
- That the rule and "sound" say what is meant; that a compound which passes is harmless; that
  `SPEC.md` reads a SMILES text as chemists do; which reason a refusal gives.
