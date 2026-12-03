# Stability

## What is proved here

`Answers.lean`:

- `run_succeeds_or_reports_error`: whatever command-line arguments it is given, the program's
  logic (`VeriMol.run`) answers in one of two fixed forms: success with exit code 0 and nothing on
  the error output, or exit code 1, nothing on the normal output and one line `error: <message>`.

## Open obligations (wanted, not proved)

- **No crash, no hang.** Every function of Core is a total Lean function: the audit refuses
  `partial`, `unsafe`, `@[implemented_by]`, `panic` and loops that need not end in Core (rule 3),
  and Lean checks that every recursion ends. That `VeriMol.run` always returns is therefore a
  property of the code that Lean and the audit check; there is no separate theorem about running
  time or memory.
- **Bounds on time and memory.** Not proved. The canonical form gives up above 1,000 atoms and when
  too many numberings look alike (`run_canonical_of_read` says these errors can come, not when);
  `CLAIMS.md`, "Known compounds", gives measured costs.
- **The printing step.** `run_succeeds_or_reports_error` is about the answer that `VeriMol.run`
  computes; writing it out (`CODE/Main.lean`) is trusted, not proved (`CLAIMS.md`, "Trusted").
