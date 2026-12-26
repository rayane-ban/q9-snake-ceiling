# First test: symmetric coil of length 96 in Q8? (24 Dec 2026)
Symmetric (Kautz/natural) coil: v_{i+h} = v_i xor t. Exact max c(n) known only to n=7 (46). Q8 best known 94;
general coils max 96 in Q8 (proven), so c(8) is 94 or 96. A 96 needs h=48, so t has even weight 2, 4, 6 or 8.

Tools: symcoil.py (SAT, lazy cuts; fine to Q7, too slow in Q8), src/symdfs.c (exact DFS, used), checkcoil.py (checker).
Calibration (symdfs): Q5 14, Q6 26, Q7 46 found (all outputs pass checkcoil.py); Q5 16, Q6 28, Q7 48 impossible.
Q7 total under 2 s. Matches the literature.

Q8, length 96:
| weight of t | result | nodes | time |
| 2 | none (exhausted) | 4.8e5 | 2 s |
| 8 | none (exhausted, 4 parts) | 4.18e9 | 37 min on 4 cores |
| 4 | not run | est 1.1e11 | ~16 h on 4 cores |
| 6 | not run | est 1.1e11 | ~16 h on 4 cores |
If 4 and 6 also come back empty, c(8) = 94 (first exact value past Q7). If either finds one, c(8) = 96.
Caveats: no proof file (checked only by code review and calibration); a second independent program (or SAT with
DRAT) should repeat any final "none". Knuth estimates have variance.
Q9 symmetric record (beat 186): exhaustive estimate 1e21-1e23 nodes, out of reach; heuristic only.
