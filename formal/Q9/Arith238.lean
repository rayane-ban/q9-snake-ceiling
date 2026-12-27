module

public import Snake240Arithmetic

@[expose] public section

/-!
# The exact certificate for 238 edges

`gap238 r K e q t` is the certificate's weighted sum of all rows at one vertex outside the snake with profile
`(r, K, e, q, t)`: the moments, the edge balance, the counts A, G1, G5, two interval cuts and our nine local rules.
`gap238_of_root_batch` turns the kernel checks of `Q9.Batch` into `0 ≤ gap238` for every admissible profile.
The numbers come from `upper/farkas_240.json` (`gen/mkarith.py`).
-/
namespace Q9.A238
open Snake240

abbrev Pf := Nat × List Nat × Int × Int × Int

def profEq (r : Nat) (K : List Nat) (e q t : Int) (p : Pf) : Bool :=
  r == p.1 && K == p.2.1 && e == p.2.2.1 && q == p.2.2.2.1 && t == p.2.2.2.2

/-- A star rule: at most `c` outside neighbours with profile `p` around a vertex with `k` outside neighbours;
`n` is the number of `k` in `p`'s list. -/
def starT (k : Nat) (p : Pf) (n c : Int) (r : Nat) (K : List Nat) (e q t : Int) : Int :=
  (if profEq r K e q t p then n else 0) - (if r == k then c else 0)

/-- A host rule: around a vertex with `k` outside neighbours, at most `cap` outside neighbours have a profile in
`P`; `cap` is the proved capacity from `C`, or else the number of outside neighbours whose degree is in `D`. -/
def hostT (k : Nat) (P : List Pf) (C : List (Pf × Int)) (D : List Nat) (r : Nat) (K : List Nat) (e q t : Int) : Int :=
  (if P.any (profEq r K e q t) then count K k else 0) -
    (if r == k then (match C.find? (fun c => profEq r K e q t c.1) with
      | some c => c.2
      | none => (D.map (count K)).sum) else 0)

def edgeW (r k : Nat) : Int :=
  let a := min r k
  let b := max r k
  let w : Int := match a, b with
    | 1,2 => 6589084
    | 1,3 => 31227326
    | 1,4 => 8875798
    | 1,5 => 33514041
    | 1,6 => 11162512
    | 1,7 => 35800755
    | 1,8 => 13449226
    | 1,9 => -100000000
    | 2,3 => 24638243
    | 2,4 => 46953084
    | 2,5 => 53093792
    | 2,6 => 51563200
    | 2,7 => 75361757
    | 2,8 => 100000000
    | 2,9 => 77648472
    | 3,4 => 30328538
    | 3,5 => 47352546
    | 3,6 => 68762484
    | 3,7 => 69710186
    | 3,8 => 81836302
    | 3,9 => -100000000
    | 4,5 => 23676273
    | 4,6 => 40300820
    | 4,7 => 38884359
    | 4,8 => 65886765
    | 4,9 => 74848163
    | 5,6 => 1909672
    | 5,7 => 25585945
    | 5,8 => 27495617
    | 5,9 => 51171890
    | 6,7 => 13746790
    | 6,8 => 17074959
    | 6,9 => 39332735
    | 7,8 => -5076836
    | 7,9 => 25585945
    | 8,9 => -13679128
    | _, _ => 0
  if r < k then w else if k < r then -w else 0

def X0 : Nat → List Nat → Int → Int → Int → Int := starT 7 (3, [2,2,7], 0, 0, 1) 1 2

def X1 : Nat → List Nat → Int → Int → Int → Int := starT 5 (3, [2,2,5], 0, 0, 0) 1 1

def X2 : Nat → List Nat → Int → Int → Int → Int := starT 8 (3, [1,2,8], 0, 0, 1) 1 1

def X3 : Nat → List Nat → Int → Int → Int → Int := starT 8 (3, [2,3,8], 0, 0, 2) 1 2

def X4 : Nat → List Nat → Int → Int → Int → Int := starT 9 (3, [2,2,9], 0, 0, 2) 1 2

def X5 : Nat → List Nat → Int → Int → Int → Int := starT 7 (3, [1,1,7], 0, 0, 0) 1 0

def X6 : Nat → List Nat → Int → Int → Int → Int := starT 3 (6, [3,3,3,3,3,3], 0, 0, 0) 6 0

def P7 : List Pf := [(2, [3,3], 0, 1, 1), (3, [1,3,7], 0, 0, 1), (3, [2,3,4], 0, 0, 0), (3, [3,3,3], 0, 0, 0), (4, [3,3,3,7], 0, 0, 1), (7, [3,3,3,3,3,3,3], 0, 0, 2)]

def C7 : List (Pf × Int) := [((3, [1,3,7], 0, 0, 1), 1), ((3, [2,2,7], 0, 0, 1), 2), ((3, [2,3,4], 0, 0, 0), 0), ((3, [3,3,3], 0, 0, 0), 0), ((3, [1,3,5], 0, 0, 0), 0), ((3, [1,4,4], 0, 0, 0), 0), ((3, [2,2,5], 0, 0, 0), 0), ((3, [2,2,7], 0, 1, 0), 1), ((3, [2,4,5], 0, 0, 1), 1), ((3, [3,3,7], 0, 0, 2), 1), ((3, [4,4,7], 0, 0, 3), 1), ((3, [1,2,6], 0, 0, 0), 0), ((3, [2,3,6], 0, 0, 1), 1), ((3, [2,4,7], 0, 0, 2), 1)]

def D7 : List Nat := [2,3,4,7]

def X7 : Nat → List Nat → Int → Int → Int → Int := hostT 3 P7 C7 D7

def P8 : List Pf := [(2, [2,3], 1, 0, 1), (3, [2,2,5], 0, 0, 0), (3, [2,2,7], 0, 0, 1), (3, [2,2,7], 0, 1, 0), (3, [2,3,4], 0, 0, 0), (3, [2,4,5], 0, 0, 1)]

def C8 : List (Pf × Int) := [((2, [2,2], 0, 1, 0), 0), ((2, [2,3], 1, 0, 1), 0), ((2, [2,3], 1, 1, 0), 1), ((2, [2,4], 0, 1, 1), 0), ((2, [3,3], 0, 2, 0), 1), ((2, [2,4], 0, 2, 0), 0), ((2, [2,6], 0, 2, 1), 0), ((2, [3,3], 0, 1, 1), 2)]

def D8 : List Nat := [2,3]

def X8 : Nat → List Nat → Int → Int → Int → Int := hostT 2 P8 C8 D8

def gap238 (r : Nat) (K : List Nat) (e q t : Int) : Int :=
  let R := Int.ofNat r
  let A := flag (r == 2 && e == 0 && q == 1 && t == 0)
  let u := flag (r == 2 && e == 0 && q == 1 && t == 1)
  let z := flag (r == 2 && e == 1 && q == 0 && t == 1)
  let b := u * flag (K == [3,3])
  let n2 := count K 2
  let n3 := count K 3
  let G1 := b - (if r ≥ 7 then min t (n3/2) else 0)
  let G5 := (u+z)*flag (decide (n2 > 0)) - flag (r == 2 && t == 1 && decide (n2 > 0) && K.any (fun k => decide (k ≥ 7)))
  (-100000000) + (29034365)*R + (22351528)*e + (-2286714)*q + (25585945)*((R-2)*(R-3)-t) +
    (K.map (edgeW r)).sum + (44217994)*A + (17201322)*G1 + (22850855)*G5 +
    (20527454)*cut r 2 6 K t + (99457873)*cut r 3 9 K t +
    (21375291) * X0 r K e q t +
    (9277300) * X1 r K e q t +
    (16946970) * X2 r K e q t +
    (15740432) * X3 r K e q t +
    (23299231) * X4 r K e q t +
    (100000000) * X5 r K e q t +
    (100000000) * X6 r K e q t +
    (4434843) * X7 r K e q t +
    (2771777) * X8 r K e q t

def checks238 (r : Nat) (K : List Nat) : List Int :=
  [0,1].flatMap fun e =>
    (List.range (9-r+ (if r == 9 then 1 else 0))).filterMap fun qn =>
      let q := Int.ofNat qn
      let R := Int.ofNat r
      let tt := 2*(9-R)-e-R*(10-R)+ks K-2*q
      let t := tt/2
      if tt % 2 == 0 && localOK r K e q t then some (gap238 r K e q t) else none

def batchOK238 (r : Nat) (pre : List Nat) (remaining low : Nat) : Bool :=
  (multisets remaining low).all (fun K =>
    (checks238 r (pre ++ K)).all (fun g => decide (0 ≤ g)))

theorem batchStep238 (r : Nat) (pre : List Nat) (remaining low : Nat)
    (h : ∀ i ∈ List.range (10-low),
      batchOK238 r (pre ++ [low+i]) remaining (low+i) = true) :
    batchOK238 r pre (remaining+1) low = true := by
  unfold batchOK238
  apply List.all_eq_true.mpr
  intro K hK
  rw [multisets] at hK
  obtain ⟨i, hi, hm⟩ := List.mem_flatMap.mp hK
  obtain ⟨ks, hks, hEq⟩ := List.mem_map.mp hm
  subst K
  have hb := h i hi
  unfold batchOK238 at hb
  have hval := List.all_eq_true.mp hb ks hks
  simpa only [List.append_assoc, List.singleton_append] using hval

theorem gap238_mem_checks (r : Nat) (K : List Nat) (e t : Int) (qn : Nat)
    (he : e = 0 ∨ e = 1)
    (hq : qn < 9-r+(if r == 9 then 1 else 0))
    (hOK : localOK r K e (Int.ofNat qn) t = true)
    (ht : 2*t = 2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn) :
    gap238 r K e (Int.ofNat qn) t ∈ checks238 r K := by
  unfold checks238
  apply List.mem_flatMap.mpr
  refine ⟨e, ?_, ?_⟩
  · rcases he with rfl | rfl <;> simp
  · apply List.mem_filterMap.mpr
    refine ⟨qn, List.mem_range.mpr hq, ?_⟩
    have hdiv : (2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)/2 = t := by omega
    have hmod : (2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)%2 = 0 := by omega
    change (if ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn)%2 == 0) &&
        localOK r K e (Int.ofNat qn)
          ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
            +ks K-2*Int.ofNat qn)/2)
      then some (gap238 r K e (Int.ofNat qn)
          ((2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
            +ks K-2*Int.ofNat qn)/2)) else none) =
        some (gap238 r K e (Int.ofNat qn) t)
    rw [hdiv, hmod, hOK]
    rfl

theorem gap238_of_root_batch (r : Nat) (K : List Nat) (e t : Int) (qn : Nat)
    (hb : batchOK238 r [] r 1 = true)
    (hlen : K.length = r) (hs : SortedFrom 1 K)
    (he : e = 0 ∨ e = 1)
    (hq : qn < 9-r+(if r == 9 then 1 else 0))
    (hOK : localOK r K e (Int.ofNat qn) t = true)
    (ht : 2*t = 2*(9-Int.ofNat r)-e-Int.ofNat r*(10-Int.ofNat r)
        +ks K-2*Int.ofNat qn) :
    0 ≤ gap238 r K e (Int.ofNat qn) t := by
  have hk := multisets_complete 1 K hs
  rw [hlen] at hk
  unfold batchOK238 at hb
  have ha := List.all_eq_true.mp hb K hk
  simp only [List.nil_append] at ha
  exact of_decide_eq_true (List.all_eq_true.mp ha _
    (gap238_mem_checks r K e t qn he hq hOK ht))

theorem edgeW_antisymmetric (r k : Nat) : edgeW r k + edgeW k r = 0 := by
  have hm : min k r = min r k := Nat.min_comm k r
  have hx : max k r = max r k := Nat.max_comm k r
  by_cases h : r < k
  · have hn : ¬ k < r := by omega
    simp only [edgeW, ite_eq_left h, ite_eq_right hn]
    rw [hm, hx]
    omega
  · by_cases h' : k < r
    · simp only [edgeW, ite_eq_right h, ite_eq_left h']
      rw [hm, hx]
      omega
    · simp [edgeW, h, h']

end Q9.A238
