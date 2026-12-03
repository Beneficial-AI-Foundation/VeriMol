# Privacy

## What is proved here

Nothing yet: this folder has no specs.

## Open obligations (wanted, not proved)

- **The program saves no information to any file and sends none online.** No theorem says so.
  What holds it in place today is a machine check, not a proof: the audit (`Audit.lean`) checks on
  every build that Core (`CODE/VeriMol/`) does no input or output (rule 3), and that
  `CODE/Main.lean` declares only `main`, which is the approved copy and mentions only the names on
  its allowed list: printing to standard output and standard error, flushing standard output, and
  converting text (rule 4). No name on that list opens a file or a connection.
- A statement of this kind would have to be about `CODE/Main.lean`, which is outside every
  theorem of the project (`CLAIMS.md`, "Trusted").
