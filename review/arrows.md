# Arrows

An arrow on the graph always means a hypothesis Lean checked (NODE_STANDARDS
1). This angle checks that the graph tells the truth about what rests on
what. It may `block`.

`scripts/node_lint.py` already checks the bookkeeping (each `imports:` entry
has its `Assemble.lean` line, each imported claims file is listed). This angle
looks for what the lint cannot see.

## What to hunt for

- **Hidden re-proof.** A proof file that re-derives another node's result
  inline, under a new name, instead of taking it as a hypothesis. Look for
  `private` lemmas whose statement matches another node's claim; grep the
  other nodes' `Conclusions.lean` for the key terms.
- **Proof imported, not claim.** A proof file that imports another node's
  proof (`RNSSolutions.Other`) rather than its claims
  (`RNSNetwork.Nodes.Other.Conclusions`). A node's own helper files under
  `RNSSolutions/<Node>/` are fine.
- **A `related:` entry that should be an arrow.** If the proof in fact uses
  the other node's result, it must be a hypothesis and an `imports:` entry.
- **An arrow that should be `related:`.** An `imports:` entry the step never
  uses.
- **Planned nodes.** `planned: rests_on:` lists what the node will rest on, so
  the dashed arrows are right before any Lean exists.

## Verdict

- `block` for a hidden re-proof of another node's claim, or a proof importing
  another node's proof.
- `request_changes` for a mislabelled `related:` or `imports:` entry.
- `approve` when the graph's arrows are exactly the hypotheses Lean checks.
