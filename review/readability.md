# Readability

Can a person follow the node without reading the Lean? NODE_STANDARDS 6 is
the standard; this angle judges what the lint can only count. Uses
`request_changes`.

- **Key step** (6.4). Does `key_step:` name the lemma the argument actually
  turns on, and is the rest routine once it is understood?
- **Roadmap comments** (6.4). Does each main proof open by saying where it
  ends up and in what order?
- **Step comments** (6.7). Reading only the comments, can you follow the
  argument? Do they say what a step shows, not how the tactic works? Do they
  describe quantities in words?
- **Names** (6.3). Do helper names say what they are? Do related objects have
  related names? A theorem name describes its conclusion; a name must not
  advertise more than the statement (`…_iff` with one direction, `…_eq`
  proving `≤`). A claim name changes only to meet the standards, never to
  change what the claim says (NODE_STANDARDS 6.3).
- **Constants** (6.5). Does each chosen constant, cut-off and
  `maxHeartbeats` say which later step needs it?
- **Routine, Key, Step** (6.6). Are the labels right — nothing marked Routine
  that carries the argument?
- **History** (6.8). Does `history:` record changes of approach and dead
  ends, not only the commit log?

## Verdict

- `request_changes` for a key step that is not the real one, a proof a reader
  cannot follow from its comments, a name that misleads, or a constant with no
  stated origin.
- `approve` when a reader who skips the Lean can follow the argument.
