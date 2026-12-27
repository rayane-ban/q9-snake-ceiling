# No snake in Q9 longer than 236 edges

**Claim.** Every snake (induced path) in the 9-dimensional hypercube Q9 has at most 236 edges, that is at most
237 vertices: s(9) <= 236. The best published upper bound is 240 (John Fairfax-Ball, December 2026,
[snake-in-a-box](https://github.com/jfairfaxball-348/snake-in-a-box)); the best known snake has 191 edges.

**Corollary for coils.** Every coil (induced cycle) in Q9 has length at most 238: c(9) <= 238. Removing one vertex
of a coil with C vertices leaves an induced path with C - 1 vertices, so C - 1 <= 237. The best published coil bound
in dimension 9 is 242 (Lean proof on Leaps in Bounds, December 25, 2026), so this improves it by 4. The same holds for
symmetric coils, which are coils; no separate published bound for them in dimension 9 was found.

The repository also contains the intermediate bounds 239, 238 and 237, each checked to the same standard.

| Bound (edges) | Refuted vertex count | Rules used | SAT claims behind the rules | Folder |
|---|---|---|---|---|
| 239 | 241 | 9 | 9 star claims + 42 lemma claims | `upper/bounds/s241_239edges` |
| 238 | 240 | 13 | 9 star + 32 capacity claims | `upper/bounds/s240_238edges` |
| 237 | 239 | 33 | 17 star + 182 capacity claims | `upper/bounds/s239_237edges` |
| 236 | 238 | 36 | 17 star + 501 capacity claims | `upper/bounds/s238_236edges` |

A snake with more vertices contains a snake with exactly the refuted count, so refuting one count refutes all larger ones.

**Status.** Computer-assisted proof, checked by the author with the tools listed below. It has **not** been read by
an outside expert and is **not** peer reviewed.

**Lean.** The 238-edge bound, and with it the coil bound c(9) <= 240, is formalized in Lean 4 in `formal/`: the
theorems `Q9Ceiling.snake_9_upper` and `Q9Ceiling.coil_9_upper` in `formal/Solution.lean` use only the axioms
`propext`, `Classical.choice` and `Quot.sound`, and are stated as the Leaps in Bounds statements `UpperBound 9 238`
and `CoilUpperBound 9 240`. See `formal/README.md`. The bounds 237 and 236 are not formalized.

## The argument in one paragraph

Let S be the vertex set of a snake with s vertices and T its complement. Each vertex x of T gets a *profile*
(r, K, e, q, t): its number of T-neighbours, the sorted T-degrees of those neighbours, how many snake endpoints it
touches, and two square counts. A linear program has one variable per possible profile (about 31,000 to 40,000 of
them), the number of T vertices with that profile. Exact counting identities fix five weighted sums of these
variables in terms of s. Local rules, each a statement about what can sit inside a radius-4 ball of Q9, cap how many
neighbours of a given profile a vertex can have. Each rule is proved by a SAT solver, and the LP with all rules is
infeasible at the given s. Infeasibility is shown by an exact integer Farkas certificate. This is the same family of
method as the 240 proof, rebuilt here, with new rule types (capacity rules: a T vertex of T-degree k can host at most
c neighbours from a set of profiles), and without the 240 proof's parity rule.

`PROOF.md` gives the setup and the hand proofs of every step that is not a computer check: the local identity, the
port bounds, the forest bound, the endpoint bound, the global counting identities, and why each SAT encoding
says what the rule says.

## What was checked, and how

1. **SAT proofs.** Every rule (star rule, capacity rule, lemma) is an UNSAT claim: "a configuration breaking the rule
   cannot exist in a radius-4 ball". Each one has a CNF and a DRUP proof in `upper/certs/` (xz-compressed). Each proof
   was checked three times: by drat-trim (which converts it to LRAT), then by lrat-check and by cake_lpr, a checker
   whose correctness is proved in the CakeML theorem prover. Exact commits are in `tools/build_tools.sh`.
2. **Lazy cuts.** Some CNFs contain clauses added during solving (cycle cuts and long-snake cuts). `upper/cutcheck.py`
   checks that every such clause is sound on its own terms and present in the CNF.
3. **Two encoders.** Every rule was also encoded a second time by separately written code (`star2.py`,
   `capsat2.py` on `pairsat.py`) and found UNSAT again.
4. **Exact certificates.** For each bound, a Farkas certificate with integer multipliers (`farkas_*.json`) is checked in
   exact integer arithmetic by `farkas.py` (Python) and by `indep/check.js`, a separately written JavaScript checker
   that rebuilds the profile set and the LP rows from the rule list on its own.
5. **Real snakes.** Every rule was tested against 224,025 actual snakes of lengths 186 to 191 (`data/snakes/`): no rule
   is broken by any of them.
6. **Rules of the 240 proof that are used.** Only two of its hand rules are used (A2 and G3), and both are re-proved
   here by SAT. Its parity rule and transport rows are not used. Its rules G1, G2 and G4 were also re-proved
   (93 checks, `upper/bounds/extra/`), though the final bounds do not need them.

## What was not checked

- No outside expert has read the argument or the code.
- No Lean proof for 237 and 236. There the step from "the SAT formula is UNSAT" to "the rule holds" rests on the
  encoders being right. That is supported by two separately written encoders and the real-snake test, and argued in
  `PROOF.md`, but not formally proved. For 238 it is proved in Lean (`formal/`).
- The same holds for the LP: the profile set and rows are built by code (twice, in Python and JavaScript), following
  the hand derivations in `PROOF.md`.
- The method stops at 236 here: attempts at 235 did not make the LP infeasible.

## Re-running the checks

```bash
bash tools/build_tools.sh        # drat-trim, lrat-check, cake_lpr at the pinned commits
bash verify_all.sh lp            # exact certificates, both checkers (seconds)
bash verify_all.sh snakes        # rules against the 224,025 snakes (more than 30 minutes)
bash verify_all.sh certs         # all SAT proofs, three checkers each (many hours; the largest needs ~1 GB of disk)
```

Needs Python 3 with numpy, scipy and python-sat, Node.js, xz, gcc and make. Logs of the original runs are in each
`upper/bounds/*` folder.

## Layout

- `PROOF.md`: setup, hand proofs, and how each step is checked.
- `upper/lp240.py`, `upper/profiles.py`: profile set and LP rows; `upper/farkas.py`: exact certificate.
- `upper/lemmas.py`, `upper/capsat.py`, `upper/iterate*.py`, `upper/fill*.py`: SAT encodings and the search for rules.
- `upper/star2.py`, `upper/capsat2.py`, `upper/pairsat.py`: second encoders. `upper/indep/check.js`: second certificate checker.
- `upper/rules_*.json`: the rule sets; `upper/certs/`: CNFs, proofs and cut lists.
- `upper/bounds/`: specs, certificates and logs for each bound.
- `coil_RESULTS.md`: notes from a separate, unfinished search for symmetric coils in Q8.

## How this was made

The searches, encodings and checks were run with the help of an AI assistant (Claude, by Anthropic).

## Licence

Code (scripts, encoders, checkers): MIT, see `LICENSE`. Paper, write-up, data, CNF formulas, proofs and
certificates: CC BY 4.0, see `licenses/CC-BY-4.0.md`.

## Citation

See `CITATION.cff`.

## Author

Rayane Ban El Mahdi (GitHub: rayane-ban).
