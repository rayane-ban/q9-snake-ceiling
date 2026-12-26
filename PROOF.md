# Snakes in Q9: s(9) <= 236 edges (and c(9) <= 238)

Sections A-E prove the first step (no snake with 241 vertices, so s(9) <= 239); section F goes down to 236 and section
H gives the coil corollary. Folder names in this file map to the repository as: prove_240 -> upper/bounds/s240_238edges,
prove_239 -> upper/bounds/s239_237edges, prove_238 -> upper/bounds/s238_236edges; the 239 files are in
upper/bounds/s241_239edges.

Draft write-up of the argument and of how each step is checked. Status: every computational step checked here;
hand steps are the short counting arguments below. Not peer reviewed, no Lean proof.

## Setup
S = vertex set of an induced path (snake) in Q9 with s = 241 vertices, T = complement (|T| = 271).
For x in T: r = number of T-neighbours (T-degree); K = sorted T-degrees of those neighbours; n_d = number of
T-neighbours of T-degree d; h = r - n_1; e = number of snake endpoints adjacent to x; q = number of squares through x
whose other three corners are in S; t = number of squares through x whose four corners are in T. The profile of x is
(r, K, e, q, t). The LP has one variable x_p >= 0 per possible profile p: the number of T vertices with profile p.

## A. Facts about one vertex (pure combinatorics; proofs here)
A1 (local identity). 2q = 2(9-r) - e - r(10-r) + sum(K) - 2t.
  Proof. For a T-direction i and another direction d, look at the corner x+i+d. Summing T-degrees of the T-neighbours:
  sum(K) = r + 2t + M_T, where M_T counts pairs {i T-direction, d S-direction} with x+i+d in T (the r counts x itself;
  pairs of two T-directions with corner in T are the t all-T squares, each seen from both sides). Summing over the 9-r
  S-neighbours z = x+d their number of S-neighbours other than x (2, or 1 for an endpoint): 2(9-r) - e = 2q + M_S, with
  M_S the mixed pairs whose corner is in S. M_T + M_S = r(9-r). Eliminating M_T, M_S gives A1.
A2 (port bounds). For a T-neighbour y = x+i of T-degree k, let l = number of all-T squares containing edge xy. Then
  max(0, r+k-10) <= l <= min(h-1, k-1) if k > 1, and l = 0 if k = 1; sum of l over the r ports = 2t; t <= C(h,2).
  Proof. l counts directions d != i with x+d and y+d in T. x has r-1 such T-directions and y has k-1, both among the 8
  directions != i, so they share at least r+k-10. x+d is then a T-neighbour of x with T-degree >= 2 (non-leaf), so
  l <= h-1; y+d is a T-neighbour of y other than x, so l <= k-1. Each all-T square at x contains two edges at x.
  An all-T square at x is fixed by its two ports, both non-leaf, so t <= C(h,2).
A3 (forest). The graph on the 9-r S-directions of x, with an edge {d,d'} when x+d+d' is in S, has no cycle (a cycle
  would give a cycle inside the snake), so q <= 8-r for r <= 8 and q = 0 for r = 9.
A4 (endpoints). Odd s: the two endpoints have the same parity, so e <= 2. (Even s: opposite parity, e <= 1.)
The profile set used: all (r, K, e, q, t) with r = 0..9, K a multiset of size r from 1..9 satisfying A1-A4,
minus the six profiles of lemma L1 below. That gives 40,436 profiles.

## B. Global counting identities (proofs here)
B1  sum_x 1 = 512 - s.
B2  sum_x r = 4606 - 16 s: edges leaving S number 9s - 2(s-1) = 7s + 2; sum of T-degrees = 9|T| - (7s+2).
B3  sum_x e = 16: each endpoint has one S-neighbour and 8 T-neighbours.
B4  sum_x q = s - 2: each two-step piece v(i-1), v(i), v(i+1) of the snake spans one square, whose fourth corner is in T
    (the snake is induced), and every square with three S corners arises this way.
B5  sum_x M = 3076 - 12 s with M = (r-2)(r-3) - t. Count the 4608 squares of Q9 by their S corners: F3 = s-2 with three
    (B4), none with four; squares with two adjacent S corners F2a = 8(s-1) - 2F3 = 6s-4 (each snake edge lies in 8
    squares); vertex-square incidences 36s = 3F3 + 2F2a + 2F2o + F1; total 4608 = F3 + F2a + F2o + F1 + F, with F the
    all-T squares. So F2o = 28s - 4600 + F. A T vertex has both square-neighbours in S exactly in the F3 squares (once)
    and the F2o squares (twice), so sum C(9-r,2) = 57s - 9202 + 2F, and sum t = 4F. Since (r-2)(r-3) = 2C(9-r,2) + 12r - 66,
    sum M = 2(57s-9202+2F) + 12(4606-16s) - 66(512-s) - 4F = 3076 - 12s.
B6  Degree balance: for degrees a < b, the edges between a T vertex of degree a and one of degree b counted from both
    sides agree: sum over r=a of n_b = sum over r=b of n_a.

## C. Facts proved by SAT (radius-4 ball, induced-path rules, at most 2 endpoints of any parity)
All claims say "this configuration cannot occur near a vertex of a snake with more than 130 vertices". The encoder adds
two kinds of cut clauses on the way: a set of ball vertices spanning at least as many edges as vertices cannot all be in
S (a snake has no cycle), and a whole S component inside distance 3 is impossible (it has at most 130 vertices, the
snake has 241). Each cut is re-checked by checkcert.py. Each UNSAT answer has a proof file checked by drat-trim, then
converted to LRAT and checked by lrat-check and by cake_lpr (the formally verified checker).
L1  Six profiles cannot occur (the first also has a hand proof: if all 9 neighbours of x are in S, take an S-neighbour
    v = x+i and a snake neighbour w = v+j of it; x+j is in S and adjacent to w, so w's two snake neighbours are v and x+j,
    both at distance 1 from x; hence the snake component through v stays within distance 2 of x, at most 45 vertices): (0,(),2,8,0), (1,(1),0,4,0), (1,(1),2,3,0), (2,(1,1),0,0,0), (2,(1,2),1,0,0), (2,(2,2),0,0,1).
L2  (endpoint rule, replaces the 240 team's A <= 2) A vertex with (r,e,q,t) = (2,0,1,0) and T-directions a,b has
    x+a+b in S and an endpoint (lemma A_corner); an endpoint is that corner for at most one such vertex (A_unique).
    Hence the number of such vertices is at most 2.
L3  (owner rule, replaces the 240 team's G3) Call x with (r,e,q,t) = (2,0,1,1) an unmarked owner (u) and (2,1,0,1) a
    marked owner (z). x has exactly one all-T square; its corner c = x+a+b (a,b the T-directions of x) is in T.
    At a T vertex c: if r(c) <= 6 no owner has corner c (lemmas G3_r1..r6); if r(c) >= 7 then 2U + Z <= n2+n3+n4 of c
    (lemmas G3_r7..r9_m*), and U + Z <= t(c) since distinct owners give distinct all-T squares at c.
    Summing over c: sum_x (2u + z) <= sum over r >= 7 of min(2t, n2+n3+n4).
L4  Nine star rules: a T vertex of T-degree k has at most c T-neighbours of profile p:
    (k=7, p=(3,(2,2,7),0,0,1), c=2), (5,(3,(2,2,5),0,0,0),1), (4,(3,(2,3,4),0,0,0),1), (8,(3,(1,2,8),0,0,1),1),
    (3,(3,(3,3,3),0,0,0),1), (8,(3,(2,3,8),0,0,2),2), (9,(3,(2,2,9),0,0,2),2), (7,(7,(3,3,3,3,3,3,7),0,0,4),0),
    (3,(6,(3,3,3,3,3,3),0,0,0),0). Each gives the row n_k(p) x_p <= c * (number of T vertices of degree k).
    Each was found and refuted at c+1 by two separately written encoders.

## D. The contradiction
The rows B1-B6, L2, L3, L4 over the 40,436 profiles have no solution with x >= 0: integer multipliers y (>= 0 on the
inequalities) give y.A >= 8 on every profile column and y.b = -17,707,874 < 0 (farkas_239final.json). Checked exactly by
farkas.py and, independently, by indep/check239.js, which rebuilds profiles and rows from this text.
None of the 240 team's lemmas is used except as restated and re-proved in L1-L3.

## E. Checks on real data
The nine star caps hold in all 224,025 Q9 snakes of length 186-191 from our runs (none breaks a cap; 3 met exactly).

## F. Going lower: 238 and 237 (Dec 26)
L5 (capacity rules, new). For a T vertex with full profile h of T-degree k and a set P of profiles, c(h) = the largest
    number of T-neighbours with profile in P that SAT cannot refute (capsat.py; refutation of c(h)+1 re-checked by the
    second encoder capsat2.py and by the three proof checkers). Counting the edges between a degree-k vertex and a
    P-neighbour from both ends gives the row  sum_{p in P} n_k(p) x_p <= sum_{r(h)=k} c(h) x_h, where a host without a
    computed c(h) uses the trivial count of its T-neighbours whose degree occurs in P.
238 (no snake with 240 vertices; even s, so e <= 1 and only the four L1 profiles with e <= 1 arise): rows B1-B6, L2, L3,
    9 star rules and 4 capacity rules (32 capacities below the trivial count) - prove_240 files: farkas_238final.json,
    indep/spec238.json, check238_*.log.
237 (no snake with 239 vertices; odd s): rows B1-B6, L2, L3, 17 star rules and 16 capacity rules (182 capacities below
    the trivial count) - prove_239/ (farkas, spec, all checker logs, real-snake check: no violation in 224,025 snakes).
236 (no snake with 238 vertices; even s): rows B1-B6, L2, L3, 17 star rules and 19 capacity rules (501 capacities below
    the trivial count) - prove_238/ (farkas, spec, caps_check.log, star logs, indep.log, realdata.log).

## G. More owner rules re-proved (for the push below 236)
L6  At a T corner c of T-degree r >= 7 with n3 T-neighbours of T-degree 3 and n2 of T-degree 2 (lemmas G1_*, G4_*, G2_*):
    unmarked owners whose two companions have T-degree 3 (a33) number at most floor(n3/2); 4 a33 + Z <= 2 n3; marked owners
    Z = 0 if r = 7, and Z <= n2, Z <= 2 n3 if r >= 8. With U + Z <= t these give the 240 team's rows G1, G2, G4.
L7  (their G5, by hand from L3) An owner x with a T-degree-2 companion w: w's T-neighbours are exactly c and x, so w has
    t = 1, a degree-2 neighbour (x) and a neighbour of degree >= 7 (c, by L3); and w is the companion of no other owner.
    So the owners with a degree-2 companion are at most the vertices with r = 2, t = 1, n2 > 0, max K >= 7.
L8  (corner capacity, new) For a T corner with full profile h and a set P of owner profiles (r = 2, t = 1, (e,q) = (0,1) or
    (1,0)), c(h) = the most owners with profile in P whose corner is this vertex (SAT, two encoders). Each owner has exactly
    one corner, in T, of T-degree >= 7 (L3), so sum_{p in P} x_p <= sum_{r(h) >= 7} c(h) x_h; an uncomputed corner uses
    min(t, n2+n3+n4) (L3).

## H. Corollary for coils
A coil is an induced cycle; its length is its number of vertices C (C is even, since Q9 is bipartite). Remove one vertex
v. Its two cycle neighbours are both adjacent to v, so they have the same parity and are not adjacent to each other; no
other pair of remaining vertices changes. So the remaining C - 1 vertices induce a path: a snake with C - 1 vertices.
Section F refutes 238 vertices, so C - 1 <= 237 and C <= 238. Symmetric coils are coils, so the same bound holds.
Published coil bound for Q9 at the time of writing: 242 (Leaps in Bounds, Lean, 2026-12-25).
