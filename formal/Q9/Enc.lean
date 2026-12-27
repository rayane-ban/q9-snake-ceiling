module

public import Q9.Rup

@[expose] public section

/-!
# The CNF encoding of one local rule, and why it is sound

Every clause of a local claim is named by a `Tag`. `gen` turns a tag into its clause and `valid` checks the
tag's parameters. The set `S` of snake vertices near the centre is given by `inS : Nat → Bool` on the vertices
`0, …, 511` of the 9-cube (bit `i` of a number is coordinate `i`). Every other variable has a fixed meaning,
computed from `inS` by `beta`. Under the hypotheses `Hyp` (facts that hold for every snake with 240 vertices,
proved in `Q9.Geometry`), `beta` makes every valid tag's clause true, so a successful RUP check of the clauses
is a contradiction (`refute`).
-/
namespace Q9.Enc
open Q9.Rup

/-! ### Literals and vertices -/

def P (v : Nat) : Nat := 2 * v
def N (v : Nat) : Nat := 2 * v + 1

/-- The unit vector of direction `i`. -/
def e (i : Nat) : Nat := 1 <<< i
/-- The neighbour of `u` in direction `i`. -/
def nb (u i : Nat) : Nat := u ^^^ (1 <<< i)

def pop (u : Nat) : Nat := ((List.range 9).filter (fun i => u.testBit i)).length

/-- The 130 vertices of weight at most 3, in increasing order. -/
def L3 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 18, 19, 20, 21, 22, 24, 25, 26,
  28, 32, 33, 34, 35, 36, 37, 38, 40, 41, 42, 44, 48, 49, 50, 52, 56, 64, 65, 66, 67, 68, 69, 70, 72, 73, 74, 76,
  80, 81, 82, 84, 88, 96, 97, 98, 100, 104, 112, 128, 129, 130, 131, 132, 133, 134, 136, 137, 138, 140, 144, 145,
  146, 148, 152, 160, 161, 162, 164, 168, 176, 192, 193, 194, 196, 200, 208, 224, 256, 257, 258, 259, 260, 261,
  262, 264, 265, 266, 268, 272, 273, 274, 276, 280, 288, 289, 290, 292, 296, 304, 320, 321, 322, 324, 328, 336,
  352, 384, 385, 386, 388, 392, 400, 416, 448]

/-- The 36 pairs `a < b` of directions, in lexicographic order. -/
def PAIRS : List (Nat × Nat) :=
  (List.range 9).flatMap (fun a => ((List.range 9).filter (fun b => a < b)).map (fun b => (a, b)))

def pairA (k : Nat) : Nat := (PAIRS.getD k (0, 1)).1
def pairB (k : Nat) : Nat := (PAIRS.getD k (0, 1)).2

/-! ### Variable numbering (the same as `gen/enc.py`)

Profiles are only computed at the centre `0` and its nine neighbours `e a`; their variables are indexed by
`ci y`, with `ci 0 = 0` and `ci (e a) = a + 1`. -/

def ci (y : Nat) : Nat := if y = 0 then 0 else Nat.log2 y + 1
def cen (c : Nat) : Nat := if c = 0 then 0 else 1 <<< (c - 1)
def isCen (y : Nat) : Bool := y == 0 || (List.range 9).any (fun a => y == 1 <<< a)


def vb (u : Nat) : Nat := u
def vT (w i j : Nat) : Nat := 512 + (w * 10 + i) * 11 + j
def vdeg (w d : Nat) : Nat := 56832 + w * 10 + d
def vep (z : Nat) : Nat := 61952 + z
def vD (y d i j : Nat) : Nat := 62464 + ((ci y * 10 + d) * 10 + i) * 11 + j
def vE (y i j : Nat) : Nat := 73464 + (ci y * 10 + i) * 11 + j
def vq3 (y k : Nat) : Nat := 74564 + ci y * 36 + k
def vq0 (y k : Nat) : Nat := 74924 + ci y * 36 + k
def vQ3 (y i j : Nat) : Nat := 75284 + (ci y * 37 + i) * 38 + j
def vQ0 (y i j : Nat) : Nat := 89344 + (ci y * 37 + i) * 38 + j
def vEP (i j : Nat) : Nat := 103404 + i * 4 + j
def vprof (y p : Nat) : Nat := 103928 + ci y * 16 + p
def vpos (a : Nat) : Nat := 104088 + a
def vPos (i j : Nat) : Nat := 104097 + i * 11 + j

/-! ### Rules -/

/-- A local profile `(r, K, e, q, t)`. -/
structure Prof where
  r : Nat
  K : List Nat
  e : Nat
  q : Nat
  t : Nat
deriving Inhabited

/-- One local claim. `kind` 0: a vertex outside `S` with `k` outside neighbours has at most `c` outside neighbours
with profile `profs[0]`. `kind` 1: a vertex outside `S` with profile `profs[hid]` has at most `c` outside
neighbours whose profile is one of `profs[p]`, `p ∈ pset`. `kind` 2: no vertex outside `S` has profile
`profs[hid]`. -/
structure Spec where
  kind : Nat
  k : Nat
  c : Nat
  hid : Nat
  profs : List Prof
  pset : List Nat

def Spec.prof (s : Spec) (p : Nat) : Prof := s.profs.getD p default

/-! ### Counters

A counter over items `0, …, n-1` with literals `lit i` has variables `s i j` meaning "at least `j` of the first
`i` items are true". -/

inductive CK where
  | T | D | E | Q3 | Q0 | EP | Pos
deriving DecidableEq

def ckN : CK → Nat
  | .T => 9 | .D => 9 | .E => 9 | .Q3 => 36 | .Q0 => 36 | .EP => 130 | .Pos => 9

/-- Largest `j` that the numbering allows. -/
def ckM : CK → Nat
  | .T => 10 | .D => 10 | .E => 10 | .Q3 => 37 | .Q0 => 37 | .EP => 3 | .Pos => 10

def ckVar : CK → Nat → Nat → Nat → Nat → Nat
  | .T, w, _, i, j => vT w i j
  | .D, y, d, i, j => vD y d i j
  | .E, y, _, i, j => vE y i j
  | .Q3, y, _, i, j => vQ3 y i j
  | .Q0, y, _, i, j => vQ0 y i j
  | .EP, _, _, i, j => vEP i j
  | .Pos, _, _, i, j => vPos i j

def ckLit : CK → Nat → Nat → Nat → Nat
  | .T, w, _, i => N (vb (nb w i))
  | .D, y, d, i => P (vdeg (nb y i) d)
  | .E, y, _, i => P (vep (nb y i))
  | .Q3, y, _, i => P (vq3 y i)
  | .Q0, y, _, i => P (vq0 y i)
  | .EP, _, _, i => P (vep (L3.getD i 0))
  | .Pos, _, _, i => P (vpos i)

/-- Keys in range. -/
def ckKey : CK → Nat → Nat → Bool
  | .T, w, _ => w < 512
  | .D, y, d => isCen y && 1 ≤ d && d ≤ 9
  | .E, y, _ => isCen y
  | .Q3, y, _ => isCen y
  | .Q0, y, _ => isCen y
  | .EP, _, _ => true
  | .Pos, _, _ => true

def ctrClause (s : Nat → Nat → Nat) (l : Nat → Nat) (i j : Nat) : Nat → List Nat
  | 0 => [P (s i 0)]
  | 1 => [N (s (i + 1) j), P (s i j), l i]
  | 2 => [N (s (i + 1) j), P (s i j), P (s i (j - 1))]
  | 3 => [P (s (i + 1) j), N (s i j)]
  | 4 => [P (s (i + 1) j), N (s i (j - 1)), neg (l i)]
  | _ => [N (s 0 j)]

def ctrValid (n M i j w : Nat) : Bool :=
  if w = 0 then i ≤ n
  else if w = 5 then 1 ≤ j && j ≤ M
  else w ≤ 4 && i < n && 1 ≤ j && j ≤ M

/-! ### Tags -/

inductive Tag where
  | ctr (k : CK) (a b i j w : Nat)
  | deg (w d c : Nat)
  | ep (z c : Nat)
  | sq3 (y k c : Nat)
  | sq0 (y k c : Nat)
  | prof (y p c : Nat)
  | pos (a c : Nat)
  | center
  | deg2 (u a b c : Nat)
  | nonisol (u : Nat)
  | ep2
  | core (C : List Nat)
  | long (C B : List Nat)
  | aT
  | aT1
  | aH
  | aV
  | symT (i : Nat)
  | symP (a : Nat)

/-- The 27 literals that together say "vertex `y` is outside `S` and has profile `p`". -/
def profConj (y : Nat) (p : Prof) : List Nat :=
  [N (vb y), P (vT y 9 p.r), N (vT y 9 (p.r + 1))] ++
  (List.range 9).flatMap (fun d0 => [P (vD y (d0 + 1) 9 (p.K.count (d0 + 1))),
    N (vD y (d0 + 1) 9 (p.K.count (d0 + 1) + 1))]) ++
  [P (vE y 9 p.e), N (vE y 9 (p.e + 1)), P (vQ3 y 36 p.q), N (vQ3 y 36 (p.q + 1)),
    P (vQ0 y 36 p.t), N (vQ0 y 36 (p.t + 1))]

def gen (s : Spec) : Tag → List Nat
  | .ctr k a b i j w => ctrClause (ckVar k a b) (ckLit k a b) i j w
  | .deg w d c =>
    match c with
    | 0 => [N (vdeg w d), N (vb w)]
    | 1 => [N (vdeg w d), P (vT w 9 d)]
    | 2 => [N (vdeg w d), N (vT w 9 (d + 1))]
    | _ => [P (vdeg w d), P (vb w), N (vT w 9 d), P (vT w 9 (d + 1))]
  | .ep z c =>
    match c with
    | 0 => [N (vep z), P (vb z)]
    | 1 => [N (vep z), P (vT z 9 8)]
    | 2 => [N (vep z), N (vT z 9 9)]
    | _ => [P (vep z), N (vb z), N (vT z 9 8), P (vT z 9 9)]
  | .sq3 y k c =>
    let vs := [vb (nb y (pairA k)), vb (nb y (pairB k)), vb (nb (nb y (pairA k)) (pairB k))]
    if c < 3 then [N (vq3 y k), P (vs.getD c 0)] else P (vq3 y k) :: vs.map N
  | .sq0 y k c =>
    let vs := [vb (nb y (pairA k)), vb (nb y (pairB k)), vb (nb (nb y (pairA k)) (pairB k))]
    if c < 3 then [N (vq0 y k), N (vs.getD c 0)] else P (vq0 y k) :: vs.map P
  | .prof y p c =>
    let L := profConj y (s.prof p)
    if c < 27 then [N (vprof y p), L.getD c 0] else P (vprof y p) :: L.map neg
  | .pos a c =>
    if c = 0 then [N (vpos a), N (vb (e a))]
    else if c = 1 then N (vpos a) :: s.pset.map (fun p => P (vprof (e a) p))
    else [P (vpos a), P (vb (e a)), N (vprof (e a) (s.pset.getD (c - 2) 0))]
  | .center => [N (vb 0)]
  | .deg2 u a b c => [N (vb u), N (vb (nb u a)), N (vb (nb u b)), N (vb (nb u c))]
  | .nonisol u => N (vb u) :: (List.range 9).map (fun i => P (vb (nb u i)))
  | .ep2 => [N (vEP 130 3)]
  | .core C => C.map (fun v => N (vb v))
  | .long C B => C.map (fun v => N (vb v)) ++ B.map (fun w => P (vb w))
  | .aT => [P (vT 0 9 s.k)]
  | .aT1 => [N (vT 0 9 (s.k + 1))]
  | .aH => [P (vprof 0 s.hid)]
  | .aV => [P (vPos 9 (s.c + 1))]
  | .symT i => if i < s.k then [N (vb (e i))] else [P (vb (e i))]
  | .symP a => [P (vpos a)]

/-- Directions `i` (in increasing order) with `nb v i ∈ C`. -/
def inDirs (C : List Nat) (v : Nat) : List Nat := (List.range 9).filter (fun i => C.contains (nb v i))

def validTag (s : Spec) : Tag → Bool
  | .ctr k a b i j w => ckKey k a b && ctrValid (ckN k) (ckM k) i j w
  | .deg w d c => w < 512 && d ≤ 9 && c ≤ 3
  | .ep z c => z < 512 && c ≤ 3
  | .sq3 y k c => isCen y && k < 36 && c ≤ 3
  | .sq0 y k c => isCen y && k < 36 && c ≤ 3
  | .prof y p c => isCen y && p < 16 && c ≤ 29
  | .pos a c => a < 9 && c < 2 + s.pset.length
  | .center => true
  | .deg2 u a b c => u < 512 && a < b && b < c && c < 9
  | .nonisol u => u < 512
  | .ep2 => true
  | .core C => !C.isEmpty && C.length < 240 && C.all (· < 512) && C.all (fun v => 2 ≤ (inDirs C v).length)
  | .long C B => !C.isEmpty && C.length < 240 && C.all (· < 512) && B.all (· < 512) &&
      C.all (fun v => (List.range 9).all (fun i => C.contains (nb v i) || B.contains (nb v i)))
  | .aT => s.kind == 0 && s.k ≤ 9
  | .aT1 => s.kind == 0 && s.k ≤ 9
  | .aH => s.kind != 0 && s.hid < 16
  | .aV => s.kind != 2 && s.c ≤ 8
  | .symT i => i < 9
  | .symP a => s.kind != 2 && a ≤ s.c && a < 9

def profOK (p : Prof) : Bool := p.r ≤ 9 && p.K.length ≤ 9 && p.e ≤ 9 && p.q ≤ 36 && p.t ≤ 36

def specOK (s : Spec) : Bool :=
  s.profs.all profOK && s.pset.all (· < 16) && s.hid < 16

/-! ### Meanings -/

/-- Number of `i < n` with `f i`. -/
def cnt (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => cnt f n + (if f n then 1 else 0)

section Meaning
variable (s : Spec) (inS : Nat → Bool)

/-- Number of neighbours outside `S`. -/
def tcnt (u : Nat) : Nat := cnt (fun i => !inS (nb u i)) 9
def degM (w d : Nat) : Bool := !inS w && tcnt inS w == d
def epM (z : Nat) : Bool := inS z && tcnt inS z == 8
def q3M (y k : Nat) : Bool := inS (nb y (pairA k)) && inS (nb y (pairB k)) && inS (nb (nb y (pairA k)) (pairB k))
def q0M (y k : Nat) : Bool :=
  !inS (nb y (pairA k)) && !inS (nb y (pairB k)) && !inS (nb (nb y (pairA k)) (pairB k))
def dcnt (y d : Nat) : Nat := cnt (fun i => degM inS (nb y i) d) 9
def ecnt (y : Nat) : Nat := cnt (fun i => epM inS (nb y i)) 9
def q3cnt (y : Nat) : Nat := cnt (q3M inS y) 36
def q0cnt (y : Nat) : Nat := cnt (q0M inS y) 36
def profM (y : Nat) (p : Prof) : Bool :=
  !inS y && tcnt inS y == p.r && (List.range 9).all (fun d0 => dcnt inS y (d0 + 1) == p.K.count (d0 + 1)) &&
  ecnt inS y == p.e && q3cnt inS y == p.q && q0cnt inS y == p.t
def posM (a : Nat) : Bool := !inS (e a) && s.pset.any (fun p => profM inS (e a) (s.prof p))

def litM : CK → Nat → Nat → Nat → Bool
  | .T, w, _, i => !inS (nb w i)
  | .D, y, d, i => degM inS (nb y i) d
  | .E, y, _, i => epM inS (nb y i)
  | .Q3, y, _, i => q3M inS y i
  | .Q0, y, _, i => q0M inS y i
  | .EP, _, _, i => epM inS (L3.getD i 0)
  | .Pos, _, _, i => posM s inS i

/-- The intended value of every variable. -/
def beta (v : Nat) : Bool :=
  if v < 512 then inS v
  else if v < 56832 then
    let r := v - 512; decide (r % 11 ≤ cnt (litM s inS .T (r / 110) 0) (r / 11 % 10))
  else if v < 61952 then let r := v - 56832; degM inS (r / 10) (r % 10)
  else if v < 62464 then epM inS (v - 61952)
  else if v < 73464 then
    let r := v - 62464; decide (r % 11 ≤ cnt (litM s inS .D (cen (r / 1100)) (r / 110 % 10)) (r / 11 % 10))
  else if v < 74564 then
    let r := v - 73464; decide (r % 11 ≤ cnt (litM s inS .E (cen (r / 110)) 0) (r / 11 % 10))
  else if v < 74924 then let r := v - 74564; q3M inS (cen (r / 36)) (r % 36)
  else if v < 75284 then let r := v - 74924; q0M inS (cen (r / 36)) (r % 36)
  else if v < 89344 then
    let r := v - 75284; decide (r % 38 ≤ cnt (litM s inS .Q3 (cen (r / 1406)) 0) (r / 38 % 37))
  else if v < 103404 then
    let r := v - 89344; decide (r % 38 ≤ cnt (litM s inS .Q0 (cen (r / 1406)) 0) (r / 38 % 37))
  else if v < 103928 then
    let r := v - 103404; decide (r % 4 ≤ cnt (litM s inS .EP 0 0) (r / 4))
  else if v < 104088 then let r := v - 103928; profM inS (cen (r / 16)) (s.prof (r % 16))
  else if v < 104097 then posM s inS (v - 104088)
  else let r := v - 104097; decide (r % 11 ≤ cnt (litM s inS .Pos 0 0) (r / 11))

end Meaning

/-- What a snake with 240 vertices guarantees near a vertex outside it (`Q9.Geometry`), together with the
violation of the rule and the choice of coordinates. -/
structure Hyp (s : Spec) (inS : Nat → Bool) : Prop where
  center : inS 0 = false
  deg2 : ∀ u < 512, ∀ a < 9, ∀ b < 9, ∀ c < 9, a ≠ b → b ≠ c → a ≠ c → inS u = true →
    inS (nb u a) = true → inS (nb u b) = true → inS (nb u c) = false
  iso : ∀ u < 512, inS u = true → ∃ i < 9, inS (nb u i) = true
  ep2 : cnt (fun i => epM inS (L3.getD i 0)) 130 < 3
  closed : ∀ C : List Nat, C ≠ [] → C.length < 240 → (∀ v ∈ C, v < 512) → (∀ v ∈ C, inS v = true) →
    (∀ v ∈ C, ∀ i < 9, inS (nb v i) = true → nb v i ∈ C) → False
  symT : ∀ i < 9, inS (e i) = decide (s.k ≤ i)
  aT : s.kind = 0 → tcnt inS 0 = s.k
  aH : s.kind ≠ 0 → profM inS 0 (s.prof s.hid) = true
  aP : s.kind ≠ 2 → ∀ a ≤ s.c, a < 9 → posM s inS a = true

end Q9.Enc
