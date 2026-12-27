# Provenance

The files in this folder are adapted from John Fairfax-Ball's `snake-in-a-box` project
(https://github.com/jfairfaxball-348/snake-in-a-box, `formal/`, Apache License 2.0, see LICENSE-Apache-2.0-FairfaxBall),
which itself incorporates MIT-licensed modules from Leaps in Bounds (see LeapsInBounds/UPSTREAM_LICENSE.txt).

Changes made here (Rayane Ban El Mahdi, December 2026): the prefix length was changed from 242 to 240 vertices and every
number that depends on it was shifted (moments 272, 766, 16, 238, 196; S-degree sum 1682; prefix indices), the endpoint
parity lemma was re-indexed, the 242-specific dual (`sum_dual`, `no242_of_structural_sums`) was removed, and the
certificate batches were dropped. The geometric lemmas themselves are unchanged and re-checked by Lean.

## Files in this Lean project and their licences

- `Snake240*.lean`: adapted from John Fairfax-Ball's work, Apache License 2.0 (`LICENSE-Apache-2.0-FairfaxBall`).
  Each file keeps its original licence; the changes are listed above.
- `LeapsInBounds/`: MIT, Copyright (c) 2025 Daniel Munro (`LeapsInBounds/UPSTREAM_LICENSE.txt`), as vendored by
  Fairfax-Ball.
- Everything else (`Q9/`, `Challenge.lean`, `Solution.lean`, `comparator.json`, `formalization.yaml`): Copyright (c)
  2026 Rayane Ban El Mahdi, MIT (the repository's `LICENSE`).
