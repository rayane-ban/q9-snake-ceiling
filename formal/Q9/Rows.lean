module

public import Q9.Geometry
public import Q9.Arith238

@[expose] public section

/-!
# From the local claims to the rows of the certificate

Double counting turns a local claim ("around a vertex of degree `k`, at most `c` outside neighbours have a
profile in `P`") into a sum over all vertices outside the snake: `star_row`, `host_row`, `excl_row`.
-/
namespace Q9.Rows
open Q9.Enc Q9.Geo Q9.A238 LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell Snake240

local notation "Fl" => LeapsInBounds.Proofs.HypercubeShell.flip

/-- The profile of a vertex. -/
noncomputable def pf (G : CubeSubgraph 9) (w : Fin 9 → Bool) : Pf :=
  (G.yDeg w, actualProfile G w, (G.eps1 w : Int), (G.rCount w : Int), (squareCount G w : Int))

def toPf (p : Prof) : Pf := (p.r, p.K, p.e, p.q, p.t)

def peq (a b : Pf) : Bool := profEq a.1 a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 b

theorem peq_iff (a b : Pf) : peq a b = true ↔ a = b := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := a
  obtain ⟨b1, b2, b3, b4, b5⟩ := b
  simp [peq, profEq, Prod.mk.injEq, and_assoc]

theorem aprof_iff (G : CubeSubgraph 9) (w : Fin 9 → Bool) (p : Prof) :
    AProf G w p ↔ w ∈ G.Y ∧ pf G w = toPf p := by
  unfold AProf pf toPf
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, by rw [h4], by rw [h5], by rw [h6]⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨h1, h2, h3, by exact_mod_cast h4, by exact_mod_cast h5, by exact_mod_cast h6⟩

/-! ### Double counting -/

open Classical in
theorem dirs_card (G : CubeSubgraph 9) (x : Fin 9 → Bool) (B : (Fin 9 → Bool) → Prop) [DecidablePred B] :
    ((exteriorDirs G x).filter (fun j => B (Fl x j))).card = (G.Y.filter (fun z => Adj x z ∧ B z)).card := by
  apply Finset.card_bij (fun j _ => Fl x j)
  · intro j hj
    simp only [exteriorDirs, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    simp only [Finset.mem_filter]
    exact ⟨hj.1, adj_iff_exists_flip.mpr ⟨j, rfl⟩, hj.2⟩
  · intro i _ j _ h; exact flip_inj_coord h
  · intro z hz
    simp only [Finset.mem_filter] at hz
    obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hz.2.1
    refine ⟨j, ?_, rfl⟩
    simp only [exteriorDirs, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hz.1, hz.2.2⟩

theorem double_count (G : CubeSubgraph 9) (A B : (Fin 9 → Bool) → Prop) [DecidablePred A] [DecidablePred B] :
    (∑ x ∈ G.Y, if A x then ((((exteriorDirs G x).filter (fun j => B (Fl x j))).card : Nat) : Int) else 0) =
      ∑ y ∈ G.Y, if B y then ((((exteriorDirs G y).filter (fun j => A (Fl y j))).card : Nat) : Int) else 0 := by
  classical
  have e1 : ∀ x, (if A x then ((((exteriorDirs G x).filter (fun j => B (Fl x j))).card : Nat) : Int) else 0) =
      ∑ z ∈ G.Y, if A x ∧ Adj x z ∧ B z then (1 : Int) else 0 := by
    intro x
    rw [dirs_card, Finset.card_filter]
    by_cases hA : A x
    · simp [hA]
    · simp [hA]
  have e2 : ∀ y, (if B y then ((((exteriorDirs G y).filter (fun j => A (Fl y j))).card : Nat) : Int) else 0) =
      ∑ z ∈ G.Y, if B y ∧ Adj y z ∧ A z then (1 : Int) else 0 := by
    intro y
    rw [dirs_card, Finset.card_filter]
    by_cases hB : B y
    · simp [hB]
    · simp [hB]
  simp only [e1, e2]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro y _
  apply Finset.sum_congr rfl; intro x _
  have : (A x ∧ Adj x y ∧ B y) ↔ (B y ∧ Adj y x ∧ A x) := by rw [adj_symm]; tauto
  simp only [this]

/-! ### Rows -/

/-- Number of outside neighbours (by direction) of degree `k` is the count of `k` in the profile. -/
theorem count_dirs (G : CubeSubgraph 9) (x : Fin 9 → Bool) (k : Nat) :
    count (actualProfile G x) k = ((((exteriorDirs G x).filter (fun j => G.yDeg (Fl x j) = k)).card : Nat) : Int) :=
  profile_count_directional G x k

theorem first_part (G : CubeSubgraph 9) (P : List Pf) (k : Nat) :
    (∑ y ∈ G.Y, if P.any (peq (pf G y)) then count (actualProfile G y) k else 0) =
      ∑ x ∈ G.Y, if G.yDeg x = k then
        ((((exteriorDirs G x).filter (fun j => P.any (peq (pf G (Fl x j))) = true)).card : Nat) : Int) else 0 := by
  classical
  have := double_count G (fun x => G.yDeg x = k) (fun y => P.any (peq (pf G y)) = true)
  rw [this]
  apply Finset.sum_congr rfl; intro y _
  by_cases h : P.any (peq (pf G y)) = true
  · simp only [h, if_true]; rw [count_dirs]
  · simp only [h]; simp

/-- Counted neighbours of a claim are the outside neighbours whose profile is in the list. -/
theorem counted_eq (G : CubeSubgraph 9) (s : Spec) (P : List Pf) (hP : s.pset.map (fun q => toPf (s.prof q)) = P)
    (x : Fin 9 → Bool) :
    (counted G s x).card = ((exteriorDirs G x).filter (fun j => P.any (peq (pf G (Fl x j))) = true)).card := by
  classical
  unfold counted
  congr 1
  apply Finset.filter_congr
  intro j hj
  have hY : Fl x j ∈ G.Y := by simpa [exteriorDirs] using hj
  rw [← hP]
  simp only [List.any_map, List.any_eq_true, Function.comp, peq_iff, aprof_iff]
  constructor
  · rintro ⟨q, hq, _, he⟩; exact ⟨q, hq, he⟩
  · rintro ⟨q, hq, he⟩; exact ⟨q, hq, hY, he⟩

/-- A star claim gives its row. -/
theorem star_row (G : CubeSubgraph 9) (hcard : G.S.card = 240) (hsn : G.isSnake = true) (s : Spec)
    (hcert : ∀ inS, Hyp s inS → False) (hkind : s.kind = 0) (p : Pf) (n : Int)
    (hP : s.pset.map (fun q => toPf (s.prof q)) = [p]) (hn : count p.2.1 s.k = n) :
    (∑ x ∈ G.Y, starT s.k p n s.c (G.yDeg x) (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int)
      (squareCount G x : Int)) ≤ 0 := by
  classical
  unfold starT
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ x ∈ G.Y, if profEq (G.yDeg x) (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int)
      (squareCount G x : Int) p then n else 0) =
      ∑ y ∈ G.Y, if [p].any (peq (pf G y)) then count (actualProfile G y) s.k else 0 := by
    apply Finset.sum_congr rfl; intro y _
    have : [p].any (peq (pf G y)) = profEq (G.yDeg y) (actualProfile G y) (G.eps1 y : Int) (G.rCount y : Int)
        (squareCount G y : Int) p := by simp [peq, pf]
    rw [this]
    by_cases h : profEq (G.yDeg y) (actualProfile G y) (G.eps1 y : Int) (G.rCount y : Int) (squareCount G y : Int) p
    · simp only [h, if_true]
      have e := (peq_iff (pf G y) p).mp (by simpa [peq, pf] using h)
      rw [← hn, ← e]; rfl
    · simp [h]
  rw [h1, first_part]
  have h2 : ∀ x ∈ G.Y, (if G.yDeg x = s.k then
      ((((exteriorDirs G x).filter (fun j => [p].any (peq (pf G (Fl x j))) = true)).card : Nat) : Int) else 0) ≤
      (if G.yDeg x == s.k then (s.c : Int) else 0) := by
    intro x hx
    by_cases hk : G.yDeg x = s.k
    · have := claim_cap G hcard hsn s hcert (by rw [hkind]; decide) x hx hk (fun h => absurd hkind h)
      rw [counted_eq G s [p] hP] at this
      simp only [hk, if_true, beq_self_eq_true]
      exact_mod_cast this
    · have : (G.yDeg x == s.k) = false := by simp [hk]
      simp [hk, this]
  have := Finset.sum_le_sum h2
  omega

/-- Degree classes: outside neighbours with a profile in `P` are among those whose degree is in `D`. -/
theorem triv_bound (G : CubeSubgraph 9) (x : Fin 9 → Bool) (P : List Pf) (D : List Nat)
    (hPD : ∀ p ∈ P, p.1 ∈ D) (hDn : D.Nodup) :
    ((((exteriorDirs G x).filter (fun j => P.any (peq (pf G (Fl x j))) = true)).card : Nat) : Int) ≤
      (D.map (count (actualProfile G x))).sum := by
  classical
  have hsub : (exteriorDirs G x).filter (fun j => P.any (peq (pf G (Fl x j))) = true) ⊆ ((exteriorDirs G x).filter (fun j => G.yDeg (Fl x j) ∈ D)) := by
    intro j hj
    simp only [Finset.mem_filter, List.any_eq_true, peq_iff] at hj ⊢
    obtain ⟨hj1, p, hp, he⟩ := hj
    refine ⟨hj1, ?_⟩
    have := hPD p hp
    rw [← he] at this; exact this
  have h1 := Finset.card_le_card hsub
  have h2 : ((exteriorDirs G x).filter (fun j => G.yDeg (Fl x j) ∈ D)).card = ∑ d ∈ D.toFinset, ((exteriorDirs G x).filter (fun j => G.yDeg (Fl x j) = d)).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun j => G.yDeg (Fl x j)) (t := D.toFinset)]
    · apply Finset.sum_congr rfl
      intro d hd
      congr 1
      ext j
      rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact List.mem_toFinset.mp hd⟩, h3⟩
    · intro j hj
      have hj' := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr hj'.2)
  have h3 : (D.map (count (actualProfile G x))).sum =
      ∑ d ∈ D.toFinset, ((((exteriorDirs G x).filter (fun j => G.yDeg (Fl x j) = d)).card : Nat) : Int) := by
    rw [List.sum_toFinset _ hDn]
    congr 1
    apply List.map_congr_left
    intro d _
    exact count_dirs G x d
  rw [h3]
  have : ((((exteriorDirs G x).filter (fun j => G.yDeg (Fl x j) ∈ D)).card : Nat) : Int) = ∑ d ∈ D.toFinset,
      ((((exteriorDirs G x).filter (fun j => G.yDeg (Fl x j) = d)).card : Nat) : Int) := by
    rw [h2]; push_cast; rfl
  omega

/-- A host rule gives its row. `hC`: at a vertex of degree `k` whose profile is listed in `C`, at most the listed
number of outside neighbours have a profile in `P`. -/
theorem host_row (G : CubeSubgraph 9) (k : Nat) (P : List Pf) (C : List (Pf × Int)) (D : List Nat)
    (hPD : ∀ p ∈ P, p.1 ∈ D) (hDn : D.Nodup)
    (hC : ∀ cc ∈ C, ∀ x ∈ G.Y, G.yDeg x = k → peq (pf G x) cc.1 = true →
      ((((exteriorDirs G x).filter (fun j => P.any (peq (pf G (Fl x j))) = true)).card : Nat) : Int) ≤ cc.2) :
    (∑ x ∈ G.Y, hostT k P C D (G.yDeg x) (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int)
      (squareCount G x : Int)) ≤ 0 := by
  classical
  unfold hostT
  rw [Finset.sum_sub_distrib]
  have h1 : (∑ x ∈ G.Y, if P.any (profEq (G.yDeg x) (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int)
      (squareCount G x : Int)) then count (actualProfile G x) k else 0) =
      ∑ y ∈ G.Y, if P.any (peq (pf G y)) then count (actualProfile G y) k else 0 := rfl
  rw [h1, first_part]
  apply sub_nonpos.mpr
  apply Finset.sum_le_sum
  intro x hx
  by_cases hk : G.yDeg x = k
  · simp only [hk, if_true, beq_self_eq_true]
    cases hf : C.find? (fun c => profEq k (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int)
        (squareCount G x : Int) c.1) with
    | some cc =>
      simp only
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      apply hC cc hm x hx hk
      simpa [peq, pf, hk] using hp
    | none =>
      simp only
      exact triv_bound G x P D hPD hDn
  · have : (G.yDeg x == k) = false := by simp [hk]
    simp [hk, this]

/-- An exclusion gives its row. -/
theorem excl_row (G : CubeSubgraph 9) (hcard : G.S.card = 240) (hsn : G.isSnake = true) (s : Spec)
    (hcert : ∀ inS, Hyp s inS → False) (hkind : s.kind = 2) (hkr : s.k = (s.prof s.hid).r) (k : Nat) (p : Pf)
    (n c : Int) (hc : c = 0) (hP : toPf (s.prof s.hid) = p) :
    (∑ x ∈ G.Y, starT k p n c (G.yDeg x) (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int)
      (squareCount G x : Int)) ≤ 0 := by
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro x hx
  unfold starT
  have hn := claim_excl G hcard hsn s hcert hkind hkr x hx
  rw [aprof_iff, hP] at hn
  have : profEq (G.yDeg x) (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int) (squareCount G x : Int) p = false := by
    cases h : profEq (G.yDeg x) (actualProfile G x) (G.eps1 x : Int) (G.rCount x : Int) (squareCount G x : Int) p
    · rfl
    · exact absurd ⟨hx, (peq_iff (pf G x) p).mp (by simpa [peq, pf] using h)⟩ hn
  simp [this, hc]

end Q9.Rows
