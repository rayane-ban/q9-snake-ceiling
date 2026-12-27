module

public import Q9.Enc
public import Q9.RupB
public import Q9.RupC

@[expose] public section

/-!
# Soundness of the encoding

`tag_sound`: under `Hyp`, the intended assignment `beta` makes the clause of every valid tag true.
`refute`: so a successful RUP check of the clauses of valid tags contradicts `Hyp`.
-/
namespace Q9.Enc
open Q9.Rup

/-! ### Literals -/

theorem litTrue_P (a : Nat → Bool) (v : Nat) : litTrue a (P v) = a v := by
  unfold litTrue P
  have h1 : 2 * v / 2 = v := by omega
  have h2 : 2 * v % 2 = 0 := by omega
  rw [h1, h2]; cases a v <;> rfl

theorem litTrue_N (a : Nat → Bool) (v : Nat) : litTrue a (N v) = !a v := by
  unfold litTrue N
  have h1 : (2 * v + 1) / 2 = v := by omega
  have h2 : (2 * v + 1) % 2 = 1 := by omega
  rw [h1, h2]; cases a v <;> rfl

theorem clauseTrue_iff (a : Nat → Bool) (c : List Nat) : clauseTrue a c ↔ c.any (litTrue a) = true := by
  simp [clauseTrue, List.any_eq_true]

/-! ### Vertices stay in the cube -/

theorem shl_lt (i : Nat) (hi : i < 9) : 1 <<< i < 512 := by
  rw [Nat.shiftLeft_eq, Nat.one_mul]
  exact (Nat.pow_lt_pow_right (by decide) hi : 2 ^ i < 2 ^ 9)

theorem e_lt {i : Nat} (hi : i < 9) : e i < 512 := shl_lt i hi

theorem nb_lt {u i : Nat} (hu : u < 512) (hi : i < 9) : nb u i < 512 := by
  unfold nb
  exact (Nat.xor_lt_two_pow (n := 9) hu (shl_lt i hi))

theorem L3_lt : ∀ i, L3.getD i 0 < 512 := by
  intro i
  rw [List.getD_eq_getElem?_getD]
  by_cases h : i < L3.length
  · rw [List.getElem?_eq_getElem h]
    have hm := List.getElem_mem h
    have hall : L3.all (· < 512) = true := by decide +kernel
    exact of_decide_eq_true (List.all_eq_true.mp hall _ hm)
  · rw [List.getElem?_eq_none (by omega)]; decide

theorem pair_lt : ∀ k < 36, pairA k < 9 ∧ pairB k < 9 := by decide

theorem isCen_e {a : Nat} (ha : a < 9) : isCen (e a) = true := by
  unfold isCen e
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range]
  exact Or.inr ⟨a, ha, rfl⟩

theorem cen_ci (y : Nat) (hy : isCen y = true) : ci y < 10 ∧ cen (ci y) = y ∧ y < 512 := by
  have h : ∀ a < 9, ci (1 <<< a) < 10 ∧ cen (ci (1 <<< a)) = 1 <<< a ∧ 1 <<< a < 512 := by decide +kernel
  unfold isCen at hy
  simp only [Bool.or_eq_true, beq_iff_eq, List.any_eq_true, List.mem_range] at hy
  rcases hy with h0 | ⟨a, ha, hya⟩
  · subst h0; decide
  · subst hya; exact h a ha

/-! ### Decoding: the value `beta` gives each kind of variable -/

section Decode
variable (s : Spec) (inS : Nat → Bool)

theorem beta_vb {u : Nat} (hu : u < 512) : beta s inS (vb u) = inS u := by
  unfold beta vb; simp [hu]

theorem beta_vT {w i j : Nat} (hw : w < 512) (hi : i < 10) (hj : j < 11) :
    beta s inS (vT w i j) = decide (j ≤ cnt (fun i => !inS (nb w i)) i) := by
  unfold beta vT
  have c0 : ¬ (512 + (w * 10 + i) * 11 + j < 512) := by omega
  have c1 : 512 + (w * 10 + i) * 11 + j < 56832 := by omega
  have h0 : (512 + (w * 10 + i) * 11 + j - 512) % 11 = j := by omega
  have h1 : (512 + (w * 10 + i) * 11 + j - 512) / 110 = w := by omega
  have h2 : (512 + (w * 10 + i) * 11 + j - 512) / 11 % 10 = i := by omega
  simp only [c0, c1, ite_false, ite_true, h0, h1, h2]; rfl

theorem beta_vdeg {w d : Nat} (hw : w < 512) (hd : d < 10) :
    beta s inS (vdeg w d) = degM inS w d := by
  unfold beta vdeg
  have c0 : ¬ (56832 + w * 10 + d < 512) := by omega
  have c1 : ¬ (56832 + w * 10 + d < 56832) := by omega
  have c2 : 56832 + w * 10 + d < 61952 := by omega
  have h0 : (56832 + w * 10 + d - 56832) / 10 = w := by omega
  have h1 : (56832 + w * 10 + d - 56832) % 10 = d := by omega
  simp only [c0, c1, c2, ite_false, ite_true, h0, h1]

theorem beta_vep {z : Nat} (hz : z < 512) :
    beta s inS (vep z) = epM inS z := by
  unfold beta vep
  have c0 : ¬ (61952 + z < 512) := by omega
  have c1 : ¬ (61952 + z < 56832) := by omega
  have c2 : ¬ (61952 + z < 61952) := by omega
  have c3 : 61952 + z < 62464 := by omega
  have h0 : (61952 + z - 61952) = z := by omega
  simp only [c0, c1, c2, c3, ite_false, ite_true, h0]

theorem beta_vD {y d i j : Nat} (hy : isCen y = true) (hd : d < 10) (hi : i < 10) (hj : j < 11) :
    beta s inS (vD y d i j) = decide (j ≤ cnt (fun i => degM inS (nb y i) d) i) := by
  obtain ⟨hc10, hcen, _⟩ := cen_ci y hy
  unfold beta vD
  have c0 : ¬ (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j < 512) := by omega
  have c1 : ¬ (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j < 56832) := by omega
  have c2 : ¬ (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j < 61952) := by omega
  have c3 : ¬ (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j < 62464) := by omega
  have c4 : 62464 + ((ci y * 10 + d) * 10 + i) * 11 + j < 73464 := by omega
  have h0 : (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j - 62464) % 11 = j := by omega
  have h1 : (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j - 62464) / 1100 = ci y := by omega
  have h2 : (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j - 62464) / 110 % 10 = d := by omega
  have h3 : (62464 + ((ci y * 10 + d) * 10 + i) * 11 + j - 62464) / 11 % 10 = i := by omega
  simp only [c0, c1, c2, c3, c4, ite_false, ite_true, h0, h1, h2, h3, hcen]; rfl

theorem beta_vE {y i j : Nat} (hy : isCen y = true) (hi : i < 10) (hj : j < 11) :
    beta s inS (vE y i j) = decide (j ≤ cnt (fun i => epM inS (nb y i)) i) := by
  obtain ⟨hc10, hcen, _⟩ := cen_ci y hy
  unfold beta vE
  have c0 : ¬ (73464 + (ci y * 10 + i) * 11 + j < 512) := by omega
  have c1 : ¬ (73464 + (ci y * 10 + i) * 11 + j < 56832) := by omega
  have c2 : ¬ (73464 + (ci y * 10 + i) * 11 + j < 61952) := by omega
  have c3 : ¬ (73464 + (ci y * 10 + i) * 11 + j < 62464) := by omega
  have c4 : ¬ (73464 + (ci y * 10 + i) * 11 + j < 73464) := by omega
  have c5 : 73464 + (ci y * 10 + i) * 11 + j < 74564 := by omega
  have h0 : (73464 + (ci y * 10 + i) * 11 + j - 73464) % 11 = j := by omega
  have h1 : (73464 + (ci y * 10 + i) * 11 + j - 73464) / 110 = ci y := by omega
  have h2 : (73464 + (ci y * 10 + i) * 11 + j - 73464) / 11 % 10 = i := by omega
  simp only [c0, c1, c2, c3, c4, c5, ite_false, ite_true, h0, h1, h2, hcen]; rfl

theorem beta_vq3 {y k : Nat} (hy : isCen y = true) (hk : k < 36) :
    beta s inS (vq3 y k) = q3M inS y k := by
  obtain ⟨hc10, hcen, _⟩ := cen_ci y hy
  unfold beta vq3
  have c0 : ¬ (74564 + ci y * 36 + k < 512) := by omega
  have c1 : ¬ (74564 + ci y * 36 + k < 56832) := by omega
  have c2 : ¬ (74564 + ci y * 36 + k < 61952) := by omega
  have c3 : ¬ (74564 + ci y * 36 + k < 62464) := by omega
  have c4 : ¬ (74564 + ci y * 36 + k < 73464) := by omega
  have c5 : ¬ (74564 + ci y * 36 + k < 74564) := by omega
  have c6 : 74564 + ci y * 36 + k < 74924 := by omega
  have h0 : (74564 + ci y * 36 + k - 74564) / 36 = ci y := by omega
  have h1 : (74564 + ci y * 36 + k - 74564) % 36 = k := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, ite_false, ite_true, h0, h1, hcen]

theorem beta_vq0 {y k : Nat} (hy : isCen y = true) (hk : k < 36) :
    beta s inS (vq0 y k) = q0M inS y k := by
  obtain ⟨hc10, hcen, _⟩ := cen_ci y hy
  unfold beta vq0
  have c0 : ¬ (74924 + ci y * 36 + k < 512) := by omega
  have c1 : ¬ (74924 + ci y * 36 + k < 56832) := by omega
  have c2 : ¬ (74924 + ci y * 36 + k < 61952) := by omega
  have c3 : ¬ (74924 + ci y * 36 + k < 62464) := by omega
  have c4 : ¬ (74924 + ci y * 36 + k < 73464) := by omega
  have c5 : ¬ (74924 + ci y * 36 + k < 74564) := by omega
  have c6 : ¬ (74924 + ci y * 36 + k < 74924) := by omega
  have c7 : 74924 + ci y * 36 + k < 75284 := by omega
  have h0 : (74924 + ci y * 36 + k - 74924) / 36 = ci y := by omega
  have h1 : (74924 + ci y * 36 + k - 74924) % 36 = k := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, ite_false, ite_true, h0, h1, hcen]

theorem beta_vQ3 {y i j : Nat} (hy : isCen y = true) (hi : i < 37) (hj : j < 38) :
    beta s inS (vQ3 y i j) = decide (j ≤ cnt (q3M inS y) i) := by
  obtain ⟨hc10, hcen, _⟩ := cen_ci y hy
  unfold beta vQ3
  have c0 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 512) := by omega
  have c1 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 56832) := by omega
  have c2 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 61952) := by omega
  have c3 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 62464) := by omega
  have c4 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 73464) := by omega
  have c5 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 74564) := by omega
  have c6 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 74924) := by omega
  have c7 : ¬ (75284 + (ci y * 37 + i) * 38 + j < 75284) := by omega
  have c8 : 75284 + (ci y * 37 + i) * 38 + j < 89344 := by omega
  have h0 : (75284 + (ci y * 37 + i) * 38 + j - 75284) % 38 = j := by omega
  have h1 : (75284 + (ci y * 37 + i) * 38 + j - 75284) / 1406 = ci y := by omega
  have h2 : (75284 + (ci y * 37 + i) * 38 + j - 75284) / 38 % 37 = i := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, ite_false, ite_true, h0, h1, h2, hcen]; rfl

theorem beta_vQ0 {y i j : Nat} (hy : isCen y = true) (hi : i < 37) (hj : j < 38) :
    beta s inS (vQ0 y i j) = decide (j ≤ cnt (q0M inS y) i) := by
  obtain ⟨hc10, hcen, _⟩ := cen_ci y hy
  unfold beta vQ0
  have c0 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 512) := by omega
  have c1 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 56832) := by omega
  have c2 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 61952) := by omega
  have c3 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 62464) := by omega
  have c4 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 73464) := by omega
  have c5 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 74564) := by omega
  have c6 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 74924) := by omega
  have c7 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 75284) := by omega
  have c8 : ¬ (89344 + (ci y * 37 + i) * 38 + j < 89344) := by omega
  have c9 : 89344 + (ci y * 37 + i) * 38 + j < 103404 := by omega
  have h0 : (89344 + (ci y * 37 + i) * 38 + j - 89344) % 38 = j := by omega
  have h1 : (89344 + (ci y * 37 + i) * 38 + j - 89344) / 1406 = ci y := by omega
  have h2 : (89344 + (ci y * 37 + i) * 38 + j - 89344) / 38 % 37 = i := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, ite_false, ite_true, h0, h1, h2, hcen]; rfl

theorem beta_vEP {i j : Nat} (hi : i < 131) (hj : j < 4) :
    beta s inS (vEP i j) = decide (j ≤ cnt (fun i => epM inS (L3.getD i 0)) i) := by
  unfold beta vEP
  have c0 : ¬ (103404 + i * 4 + j < 512) := by omega
  have c1 : ¬ (103404 + i * 4 + j < 56832) := by omega
  have c2 : ¬ (103404 + i * 4 + j < 61952) := by omega
  have c3 : ¬ (103404 + i * 4 + j < 62464) := by omega
  have c4 : ¬ (103404 + i * 4 + j < 73464) := by omega
  have c5 : ¬ (103404 + i * 4 + j < 74564) := by omega
  have c6 : ¬ (103404 + i * 4 + j < 74924) := by omega
  have c7 : ¬ (103404 + i * 4 + j < 75284) := by omega
  have c8 : ¬ (103404 + i * 4 + j < 89344) := by omega
  have c9 : ¬ (103404 + i * 4 + j < 103404) := by omega
  have c10 : 103404 + i * 4 + j < 103928 := by omega
  have h0 : (103404 + i * 4 + j - 103404) % 4 = j := by omega
  have h1 : (103404 + i * 4 + j - 103404) / 4 = i := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, ite_false, ite_true, h0, h1]; rfl

theorem beta_vprof {y p : Nat} (hy : isCen y = true) (hp : p < 16) :
    beta s inS (vprof y p) = profM inS y (s.prof p) := by
  obtain ⟨hc10, hcen, _⟩ := cen_ci y hy
  unfold beta vprof
  have c0 : ¬ (103928 + ci y * 16 + p < 512) := by omega
  have c1 : ¬ (103928 + ci y * 16 + p < 56832) := by omega
  have c2 : ¬ (103928 + ci y * 16 + p < 61952) := by omega
  have c3 : ¬ (103928 + ci y * 16 + p < 62464) := by omega
  have c4 : ¬ (103928 + ci y * 16 + p < 73464) := by omega
  have c5 : ¬ (103928 + ci y * 16 + p < 74564) := by omega
  have c6 : ¬ (103928 + ci y * 16 + p < 74924) := by omega
  have c7 : ¬ (103928 + ci y * 16 + p < 75284) := by omega
  have c8 : ¬ (103928 + ci y * 16 + p < 89344) := by omega
  have c9 : ¬ (103928 + ci y * 16 + p < 103404) := by omega
  have c10 : ¬ (103928 + ci y * 16 + p < 103928) := by omega
  have c11 : 103928 + ci y * 16 + p < 104088 := by omega
  have h0 : (103928 + ci y * 16 + p - 103928) / 16 = ci y := by omega
  have h1 : (103928 + ci y * 16 + p - 103928) % 16 = p := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, ite_false, ite_true, h0, h1, hcen]

theorem beta_vpos {a : Nat} (ha : a < 9) :
    beta s inS (vpos a) = posM s inS a := by
  unfold beta vpos
  have c0 : ¬ (104088 + a < 512) := by omega
  have c1 : ¬ (104088 + a < 56832) := by omega
  have c2 : ¬ (104088 + a < 61952) := by omega
  have c3 : ¬ (104088 + a < 62464) := by omega
  have c4 : ¬ (104088 + a < 73464) := by omega
  have c5 : ¬ (104088 + a < 74564) := by omega
  have c6 : ¬ (104088 + a < 74924) := by omega
  have c7 : ¬ (104088 + a < 75284) := by omega
  have c8 : ¬ (104088 + a < 89344) := by omega
  have c9 : ¬ (104088 + a < 103404) := by omega
  have c10 : ¬ (104088 + a < 103928) := by omega
  have c11 : ¬ (104088 + a < 104088) := by omega
  have c12 : 104088 + a < 104097 := by omega
  have h0 : (104088 + a - 104088) = a := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, ite_false, ite_true, h0]

theorem beta_vPos {i j : Nat} (hi : i < 10) (hj : j < 11) :
    beta s inS (vPos i j) = decide (j ≤ cnt (posM s inS) i) := by
  unfold beta vPos
  have c0 : ¬ (104097 + i * 11 + j < 512) := by omega
  have c1 : ¬ (104097 + i * 11 + j < 56832) := by omega
  have c2 : ¬ (104097 + i * 11 + j < 61952) := by omega
  have c3 : ¬ (104097 + i * 11 + j < 62464) := by omega
  have c4 : ¬ (104097 + i * 11 + j < 73464) := by omega
  have c5 : ¬ (104097 + i * 11 + j < 74564) := by omega
  have c6 : ¬ (104097 + i * 11 + j < 74924) := by omega
  have c7 : ¬ (104097 + i * 11 + j < 75284) := by omega
  have c8 : ¬ (104097 + i * 11 + j < 89344) := by omega
  have c9 : ¬ (104097 + i * 11 + j < 103404) := by omega
  have c10 : ¬ (104097 + i * 11 + j < 103928) := by omega
  have c11 : ¬ (104097 + i * 11 + j < 104088) := by omega
  have c12 : ¬ (104097 + i * 11 + j < 104097) := by omega
  have h0 : (104097 + i * 11 + j - 104097) % 11 = j := by omega
  have h1 : (104097 + i * 11 + j - 104097) / 11 = i := by omega
  simp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, ite_false, ite_true, h0, h1]; rfl

end Decode

/-! ### Counters -/

theorem cnt_le (f : Nat → Bool) : ∀ n, cnt f n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by have := cnt_le f n; simp only [cnt]; split <;> omega

theorem cnt_mono (f : Nat → Bool) {m : Nat} : ∀ n, m ≤ n → cnt f m ≤ cnt f n
  | 0, h => by have : m = 0 := by omega
               subst this; exact Nat.le_refl _
  | n + 1, h => by
    by_cases hm : m = n + 1
    · subst hm; exact Nat.le_refl _
    · have := cnt_mono f (m := m) n (by omega); simp only [cnt]; split <;> omega

theorem cnt_all (f : Nat → Bool) : ∀ m, (∀ a < m, f a = true) → m ≤ cnt f m
  | 0, _ => Nat.le_refl 0
  | m + 1, h => by
    have ih := cnt_all f m (fun a ha => h a (by omega))
    simp only [cnt, h m (by omega), ite_true]; omega

theorem ctr_ok {a : Nat → Bool} {sv : Nat → Nat → Nat} {l : Nat → Nat} {f : Nat → Bool} {n M i j w : Nat}
    (hs : ∀ i ≤ n, ∀ j ≤ M, a (sv i j) = decide (j ≤ cnt f i))
    (hl : ∀ i < n, litTrue a (l i) = f i)
    (hv : ctrValid n M i j w = true) : clauseTrue a (ctrClause sv l i j w) := by
  rw [clauseTrue_iff]
  unfold ctrValid at hv
  by_cases w0 : w = 0
  · subst w0
    simp only [ite_true, decide_eq_true_eq] at hv
    simp [ctrClause, litTrue_P, hs i hv 0 (Nat.zero_le _)]
  by_cases w5 : w = 5
  · subst w5
    simp only [show ¬ ((5 : Nat) = 0) by decide, ite_false, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hv
    simp only [ctrClause, List.any_cons, List.any_nil, litTrue_N, hs 0 (Nat.zero_le _) j hv.2, cnt, Bool.or_false]
    simp; omega
  simp only [w0, w5, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨⟨hw4, hin⟩, hj1⟩, hjM⟩ := hv
  have e1 := hs (i + 1) (by omega) j hjM
  have e2 := hs i (by omega) j hjM
  have e3 := hs i (by omega) (j - 1) (by omega)
  have el := hl i hin
  have hc : cnt f (i + 1) = cnt f i + (if f i then 1 else 0) := rfl
  have : w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · simp only [ctrClause, List.any_cons, List.any_nil, litTrue_N, litTrue_P, e1, e2, el, Bool.or_false]
    cases hf : f i <;> simp [hf] at hc ⊢ <;> omega
  · simp only [ctrClause, List.any_cons, List.any_nil, litTrue_N, litTrue_P, e1, e2, e3, Bool.or_false]
    cases hf : f i <;> simp [hf] at hc ⊢ <;> omega
  · simp only [ctrClause, List.any_cons, List.any_nil, litTrue_N, litTrue_P, e1, e2, Bool.or_false]
    cases hf : f i <;> simp [hf] at hc ⊢ <;> omega
  · simp only [ctrClause, List.any_cons, List.any_nil, litTrue_N, litTrue_P, neg_true, e1, e3, el, Bool.or_false]
    cases hf : f i <;> simp [hf] at hc ⊢ <;> omega

section Kinds
variable (s : Spec) (inS : Nat → Bool)

theorem ck_var (k : CK) (a b i j : Nat) (hk : ckKey k a b = true) (hi : i ≤ ckN k) (hj : j ≤ ckM k) :
    beta s inS (ckVar k a b i j) = decide (j ≤ cnt (litM s inS k a b) i) := by
  cases k <;> simp only [ckKey, ckN, ckM, Bool.and_eq_true, decide_eq_true_eq] at hk hi hj
  · exact beta_vT s inS hk (by omega) (by omega)
  · exact beta_vD s inS hk.1.1 (by omega) (by omega) (by omega)
  · exact beta_vE s inS hk (by omega) (by omega)
  · exact beta_vQ3 s inS hk (by omega) (by omega)
  · exact beta_vQ0 s inS hk (by omega) (by omega)
  · exact beta_vEP s inS (by omega) (by omega)
  · exact beta_vPos s inS (by omega) (by omega)

theorem ck_lit (k : CK) (a b i : Nat) (hk : ckKey k a b = true) (hi : i < ckN k) :
    litTrue (beta s inS) (ckLit k a b i) = litM s inS k a b i := by
  cases k <;> simp only [ckKey, ckN, Bool.and_eq_true, decide_eq_true_eq] at hk hi
  · simp only [ckLit, litM, litTrue_N, beta_vb s inS (nb_lt hk hi)]
  · simp only [ckLit, litM, litTrue_P, beta_vdeg s inS (w := nb a i) (d := b) (nb_lt (cen_ci a hk.1.1).2.2 hi) (by omega)]
  · simp only [ckLit, litM, litTrue_P, beta_vep s inS (nb_lt (cen_ci a hk).2.2 hi)]
  · simp only [ckLit, litM, litTrue_P, beta_vq3 s inS hk hi]
  · simp only [ckLit, litM, litTrue_P, beta_vq0 s inS hk hi]
  · simp only [ckLit, litM, litTrue_P, beta_vep s inS (L3_lt i)]
  · simp only [ckLit, litM, litTrue_P, beta_vpos s inS hi]

theorem ctr_sound (k : CK) (a b i j w : Nat) (hv : validTag s (.ctr k a b i j w) = true) :
    clauseTrue (beta s inS) (gen s (.ctr k a b i j w)) := by
  simp only [validTag, Bool.and_eq_true] at hv
  exact ctr_ok (fun i hi j hj => ck_var s inS k a b i j hv.1 hi hj) (fun i hi => ck_lit s inS k a b i hv.1 hi) hv.2

end Kinds

/-! ### The definitional families -/

theorem range_all_congr {n : Nat} {f g : Nat → Bool} (h : ∀ d < n, f d = g d) :
    (List.range n).all f = (List.range n).all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range]
  exact ⟨fun hf d hd => (h d hd) ▸ hf d hd, fun hg d hd => (h d hd).symm ▸ hg d hd⟩

theorem window (r c : Nat) : (decide (r ≤ c) && !decide (r + 1 ≤ c)) = (c == r) := by
  by_cases h : c = r
  · subst h; simp
  · have : (c == r) = false := by simp [h]
    rw [this]; by_cases h2 : r ≤ c
    · have : r + 1 ≤ c := by omega
      simp [h2, this]
    · simp [h2]

theorem window' (r c : Nat) (x : Bool) : (decide (r ≤ c) && (!decide (r + 1 ≤ c) && x)) = ((c == r) && x) := by
  rw [← Bool.and_assoc, window]

theorem getD_mem_of_lt {l : List Nat} {c : Nat} (h : c < l.length) : l.getD c 0 ∈ l := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; exact List.getElem_mem h

section Families
variable (s : Spec) (inS : Nat → Bool)

theorem deg_sound (w d c : Nat) (hv : validTag s (.deg w d c) = true) :
    clauseTrue (beta s inS) (gen s (.deg w d c)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hw, hd⟩, hc⟩ := hv
  rw [clauseTrue_iff]
  have h1 := beta_vdeg s inS hw (show d < 10 by omega)
  have h2 := beta_vT s inS hw (show 9 < 10 by omega) (show d < 11 by omega)
  have h3 := beta_vT s inS hw (show 9 < 10 by omega) (show d + 1 < 11 by omega)
  have h4 := beta_vb s inS hw
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hw' := window d (tcnt inS w)
  unfold tcnt at hw'
  rcases hc' with rfl | rfl | rfl | rfl <;>
  · simp only [gen, List.any_cons, List.any_nil, litTrue_N, litTrue_P, h1, h2, h3, h4, degM, tcnt, Bool.or_false]
    cases hx : inS w <;> cases hy : (cnt (fun i => !inS (nb w i)) 9 == d) <;>
      simp_all <;> omega

theorem ep_sound (z c : Nat) (hv : validTag s (.ep z c) = true) :
    clauseTrue (beta s inS) (gen s (.ep z c)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨hz, hc⟩ := hv
  rw [clauseTrue_iff]
  have h1 := beta_vep s inS hz
  have h2 := beta_vT s inS hz (show 9 < 10 by omega) (show 8 < 11 by omega)
  have h3 := beta_vT s inS hz (show 9 < 10 by omega) (show 8 + 1 < 11 by omega)
  have h4 := beta_vb s inS hz
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  have hw' := window 8 (tcnt inS z)
  unfold tcnt at hw'
  rcases hc' with rfl | rfl | rfl | rfl <;>
  · simp only [gen, List.any_cons, List.any_nil, litTrue_N, litTrue_P, h1, h2, h3, h4, epM, tcnt, Bool.or_false]
    cases hx : inS z <;> cases hy : (cnt (fun i => !inS (nb z i)) 9 == 8) <;>
      simp_all <;> omega

theorem sq3_sound (y k c : Nat) (hv : validTag s (.sq3 y k c) = true) :
    clauseTrue (beta s inS) (gen s (.sq3 y k c)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hy, hk⟩, hc⟩ := hv
  rw [clauseTrue_iff]
  obtain ⟨ha, hb⟩ := pair_lt k hk
  have h1 := beta_vq3 s inS hy hk
  have hy5 := (cen_ci y hy).2.2
  have ea := beta_vb s inS (nb_lt hy5 ha)
  have eb := beta_vb s inS (nb_lt hy5 hb)
  have ec := beta_vb s inS (nb_lt (nb_lt hy5 ha) hb)
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc' with rfl | rfl | rfl | rfl <;>
  · simp only [gen]
    simp only [show (0:Nat) < 3 by decide, show (1:Nat) < 3 by decide, show (2:Nat) < 3 by decide,
      show ¬ ((3:Nat) < 3) by decide, if_true, if_false, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
      List.map_nil, List.any_cons, List.any_nil, litTrue_N, litTrue_P, h1, ea, eb, ec, q3M, Bool.or_false]
    cases inS (nb y (pairA k)) <;> cases inS (nb y (pairB k)) <;> cases inS (nb (nb y (pairA k)) (pairB k)) <;> rfl

theorem sq0_sound (y k c : Nat) (hv : validTag s (.sq0 y k c) = true) :
    clauseTrue (beta s inS) (gen s (.sq0 y k c)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hy, hk⟩, hc⟩ := hv
  rw [clauseTrue_iff]
  obtain ⟨ha, hb⟩ := pair_lt k hk
  have h1 := beta_vq0 s inS hy hk
  have hy5 := (cen_ci y hy).2.2
  have ea := beta_vb s inS (nb_lt hy5 ha)
  have eb := beta_vb s inS (nb_lt hy5 hb)
  have ec := beta_vb s inS (nb_lt (nb_lt hy5 ha) hb)
  have hc' : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hc' with rfl | rfl | rfl | rfl <;>
  · simp only [gen]
    simp only [show (0:Nat) < 3 by decide, show (1:Nat) < 3 by decide, show (2:Nat) < 3 by decide,
      show ¬ ((3:Nat) < 3) by decide, if_true, if_false, List.getD_cons_zero, List.getD_cons_succ, List.map_cons,
      List.map_nil, List.any_cons, List.any_nil, litTrue_N, litTrue_P, h1, ea, eb, ec, q0M, Bool.or_false]
    cases inS (nb y (pairA k)) <;> cases inS (nb y (pairB k)) <;> cases inS (nb (nb y (pairA k)) (pairB k)) <;> rfl

theorem profConj_length (y : Nat) (p : Prof) : (profConj y p).length = 27 := by
  simp [profConj, List.length_flatMap]; decide

theorem profConj_all (y : Nat) (p : Prof) (hy : isCen y = true) (hp : profOK p = true) :
    (profConj y p).all (litTrue (beta s inS)) = profM inS y p := by
  simp only [profOK, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨hr, hK⟩, he⟩, hq⟩, ht⟩ := hp
  have hcnt : ∀ d, p.K.count d ≤ 9 := fun d => Nat.le_trans List.count_le_length hK
  unfold profConj
  rw [List.all_append, List.all_append, List.all_flatMap]
  have hD : (List.range 9).all (fun d0 => [P (vD y (d0 + 1) 9 (p.K.count (d0 + 1))),
      N (vD y (d0 + 1) 9 (p.K.count (d0 + 1) + 1))].all (litTrue (beta s inS))) =
      (List.range 9).all (fun d0 => dcnt inS y (d0 + 1) == p.K.count (d0 + 1)) := by
    apply range_all_congr
    intro d0 hd0
    simp only [List.all_cons, List.all_nil, litTrue_P, litTrue_N,
      beta_vD s inS hy (show d0 + 1 < 10 by omega) (show 9 < 10 by omega) (show p.K.count (d0 + 1) < 11 by
        have := hcnt (d0 + 1); omega),
      beta_vD s inS hy (show d0 + 1 < 10 by omega) (show 9 < 10 by omega) (show p.K.count (d0 + 1) + 1 < 11 by
        have := hcnt (d0 + 1); omega), Bool.and_true]
    exact window _ _
  rw [hD]
  simp only [List.all_cons, List.all_nil, litTrue_P, litTrue_N, Bool.and_true, beta_vb s inS (cen_ci y hy).2.2,
    beta_vT s inS (cen_ci y hy).2.2 (show 9 < 10 by omega) (show p.r < 11 by omega),
    beta_vT s inS (cen_ci y hy).2.2 (show 9 < 10 by omega) (show p.r + 1 < 11 by omega),
    beta_vE s inS hy (show 9 < 10 by omega) (show p.e < 11 by omega),
    beta_vE s inS hy (show 9 < 10 by omega) (show p.e + 1 < 11 by omega),
    beta_vQ3 s inS hy (show 36 < 37 by omega) (show p.q < 38 by omega),
    beta_vQ3 s inS hy (show 36 < 37 by omega) (show p.q + 1 < 38 by omega),
    beta_vQ0 s inS hy (show 36 < 37 by omega) (show p.t < 38 by omega),
    beta_vQ0 s inS hy (show 36 < 37 by omega) (show p.t + 1 < 38 by omega)]
  simp only [Bool.and_assoc, window, window', profM, tcnt, ecnt, q3cnt, q0cnt]

theorem prof_sound (y p c : Nat) (hs : specOK s = true) (hv : validTag s (.prof y p c) = true) :
    clauseTrue (beta s inS) (gen s (.prof y p c)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨hy, hp⟩, hc⟩ := hv
  have hok : profOK (s.prof p) = true := by
    unfold Spec.prof
    simp only [specOK, Bool.and_eq_true] at hs
    rw [List.getD_eq_getElem?_getD]
    by_cases hl : p < s.profs.length
    · rw [List.getElem?_eq_getElem hl]; exact List.all_eq_true.mp hs.1.1 _ (List.getElem_mem hl)
    · rw [List.getElem?_eq_none (by omega)]; decide
  have hall := profConj_all s inS y (s.prof p) hy hok
  have hb := beta_vprof s inS hy hp
  rw [clauseTrue_iff]
  simp only [gen]
  by_cases hc29 : c < 27
  · simp only [hc29, if_true, List.any_cons, List.any_nil, litTrue_N, hb, Bool.or_false]
    cases hm : profM inS y (s.prof p)
    · rfl
    · rw [hm] at hall
      have hmem := getD_mem_of_lt (show c < (profConj y (s.prof p)).length by rw [profConj_length]; exact hc29)
      simp only [Bool.not_true, Bool.false_or]
      exact List.all_eq_true.mp hall _ hmem
  · simp only [hc29, if_false, List.any_cons, litTrue_P, hb, List.any_map]
    cases hm : profM inS y (s.prof p)
    · rw [hm] at hall
      have : ∃ l ∈ profConj y (s.prof p), litTrue (beta s inS) l = false := by
        have h2 : ¬ ((profConj y (s.prof p)).all (litTrue (beta s inS)) = true) := by rw [hall]; decide
        rw [List.all_eq_true] at h2
        exact Classical.byContradiction fun hn => h2 fun l hl => by
          cases h : litTrue (beta s inS) l
          · exact absurd ⟨l, hl, h⟩ hn
          · rfl
      obtain ⟨l, hl, hf⟩ := this
      simp only [Bool.false_or]
      exact List.any_eq_true.mpr ⟨l, hl, by simp [Function.comp, neg_true, hf]⟩
    · rfl

theorem pos_sound (a c : Nat) (hs : specOK s = true) (hv : validTag s (.pos a c) = true) :
    clauseTrue (beta s inS) (gen s (.pos a c)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨ha, hc⟩ := hv
  simp only [specOK, Bool.and_eq_true] at hs
  have hps : ∀ p ∈ s.pset, p < 16 := fun p hp => of_decide_eq_true (List.all_eq_true.mp hs.1.2 p hp)
  have hy := isCen_e ha
  have hA := beta_vpos s inS ha
  have hB := beta_vb s inS (e_lt ha)
  rw [clauseTrue_iff]
  simp only [gen]
  by_cases c0 : c = 0
  · simp only [c0, if_true, List.any_cons, List.any_nil, litTrue_N, hA, hB, posM, Bool.or_false]
    cases inS (e a) <;> simp
  by_cases c1 : c = 1
  · subst c1
    simp only [show ¬ ((1:Nat) = 0) by decide, if_true, if_false, List.any_cons, List.any_map, litTrue_N, hA]
    cases hm : posM s inS a
    · rfl
    · simp only [posM, Bool.and_eq_true, List.any_eq_true] at hm
      obtain ⟨_, p, hp, hpm⟩ := hm
      simp only [Bool.not_true, Bool.false_or]
      exact List.any_eq_true.mpr ⟨p, hp, by simp [Function.comp, litTrue_P, beta_vprof s inS hy (hps p hp), hpm]⟩
  · simp only [c0, c1, if_false, List.any_cons, List.any_nil, litTrue_N, litTrue_P, hA, hB, Bool.or_false]
    have hmem : s.pset.getD (c - 2) 0 ∈ s.pset := getD_mem_of_lt (by omega)
    rw [beta_vprof s inS hy (hps _ hmem)]
    cases hm : posM s inS a
    · simp only [posM, Bool.and_eq_false_iff, Bool.not_eq_false', List.any_eq_false] at hm
      rcases hm with h | h
      · simp [h]
      · have := h _ hmem; cases hx : inS (e a) <;> simp_all
    · simp

end Families

/-! ### The facts about snakes, the rule and the symmetry -/

section Semantic
variable (s : Spec) (inS : Nat → Bool) (h : Hyp s inS)
include h

theorem all_in_of_false {C : List Nat} (hC : ∀ v ∈ C, v < 512)
    (hf : ¬ (C.map (fun v => N (vb v))).any (litTrue (beta s inS)) = true) : ∀ v ∈ C, inS v = true := by
  intro v hv
  have : ¬ litTrue (beta s inS) (N (vb v)) = true := fun ht =>
    hf (List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨v, hv, rfl⟩, ht⟩)
  rw [litTrue_N, beta_vb s inS (hC v hv)] at this
  cases hx : inS v <;> simp_all

theorem core_sound (C : List Nat) (hv : validTag s (.core C) = true) :
    clauseTrue (beta s inS) (gen s (.core C)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hv
  obtain ⟨⟨⟨hne, hlen⟩, hC⟩, h2⟩ := hv
  have hC' : ∀ v ∈ C, v < 512 := fun v hv => of_decide_eq_true (List.all_eq_true.mp hC v hv)
  rw [clauseTrue_iff]
  simp only [gen]
  apply Classical.byContradiction
  intro hf
  have hin := all_in_of_false s inS h hC' hf
  apply h.closed C hne hlen hC' hin
  intro v hvC i hi hS
  apply Classical.byContradiction
  intro hnot
  have hd := of_decide_eq_true (List.all_eq_true.mp h2 v hvC)
  have hsub : List.Sublist (inDirs C v) (List.range 9) := List.filter_sublist
  have hpw : List.Pairwise (· < ·) (inDirs C v) := List.pairwise_lt_range.sublist hsub
  match hds : inDirs C v, hd, hpw with
  | a :: b :: rest, _, hpw =>
    have ha : a ∈ inDirs C v := by rw [hds]; simp
    have hb : b ∈ inDirs C v := by rw [hds]; simp
    unfold inDirs at ha hb
    rw [List.mem_filter, List.mem_range, List.contains_iff_mem] at ha hb
    have hab : a < b := (List.pairwise_cons.mp hpw).1 b (by simp)
    have hia : i ≠ a := fun e => hnot (e ▸ ha.2)
    have hib : i ≠ b := fun e => hnot (e ▸ hb.2)
    have hSa := all_in_of_false s inS h hC' hf _ ha.2
    have hSb := all_in_of_false s inS h hC' hf _ hb.2
    have := h.deg2 v (hC' v hvC) a ha.1 b hb.1 i hi (by omega) (Ne.symm hib) (Ne.symm hia) (hin v hvC) hSa hSb
    rw [hS] at this; exact Bool.noConfusion this

theorem long_sound (C B : List Nat) (hv : validTag s (.long C B) = true) :
    clauseTrue (beta s inS) (gen s (.long C B)) := by
  simp only [validTag, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hv
  obtain ⟨⟨⟨⟨hne, hlen⟩, hC⟩, hB⟩, hcl⟩ := hv
  have hC' : ∀ v ∈ C, v < 512 := fun v hv => of_decide_eq_true (List.all_eq_true.mp hC v hv)
  have hB' : ∀ v ∈ B, v < 512 := fun v hv => of_decide_eq_true (List.all_eq_true.mp hB v hv)
  rw [clauseTrue_iff]
  simp only [gen, List.any_append, Bool.or_eq_true]
  apply Classical.byContradiction
  intro hf
  have hin := all_in_of_false s inS h hC' (fun hx => hf (Or.inl hx))
  have hout : ∀ w ∈ B, inS w = false := by
    intro w hw
    have : ¬ litTrue (beta s inS) (P (vb w)) = true := fun ht =>
      hf (Or.inr (List.any_eq_true.mpr ⟨_, List.mem_map.mpr ⟨w, hw, rfl⟩, ht⟩))
    rw [litTrue_P, beta_vb s inS (hB' w hw)] at this
    cases hx : inS w <;> simp_all
  apply h.closed C hne hlen hC' hin
  intro v hvC i hi hS
  have hor := List.all_eq_true.mp (List.all_eq_true.mp hcl v hvC) i (List.mem_range.mpr hi)
  simp only [Bool.or_eq_true, List.contains_iff_mem] at hor
  rcases hor with hc | hb
  · exact hc
  · rw [hout _ hb] at hS; exact Bool.noConfusion hS

theorem sem_sound (t : Tag) (ht : t = .center ∨ (∃ u a b c, t = .deg2 u a b c) ∨ (∃ u, t = .nonisol u) ∨
    t = .ep2 ∨ t = .aT ∨ t = .aT1 ∨ t = .aH ∨ t = .aV ∨ (∃ i, t = .symT i) ∨ (∃ a, t = .symP a))
    (hv : validTag s t = true) : clauseTrue (beta s inS) (gen s t) := by
  rw [clauseTrue_iff]
  rcases ht with rfl | ⟨u, a, b, c, rfl⟩ | ⟨u, rfl⟩ | rfl | rfl | rfl | rfl | rfl | ⟨i, rfl⟩ | ⟨a, rfl⟩
  · simp [gen, litTrue_N, beta_vb s inS (show 0 < 512 by decide), h.center]
  · simp only [validTag, Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨⟨⟨hu, hab⟩, hbc⟩, hc⟩ := hv
    have h1 := h.deg2 u hu a (by omega) b (by omega) c hc (by omega) (by omega) (by omega)
    simp only [gen, List.any_cons, List.any_nil, litTrue_N, beta_vb s inS hu, beta_vb s inS (nb_lt hu (show a < 9 by omega)),
      beta_vb s inS (nb_lt hu (show b < 9 by omega)), beta_vb s inS (nb_lt hu hc), Bool.or_false]
    cases h0 : inS u <;> cases ha : inS (nb u a) <;> cases hb : inS (nb u b) <;> simp_all
  · simp only [validTag, decide_eq_true_eq] at hv
    simp only [gen, List.any_cons, litTrue_N, beta_vb s inS hv, List.any_map]
    cases h0 : inS u
    · rfl
    · obtain ⟨i, hi, hS⟩ := h.iso u hv h0
      simp only [Bool.not_true, Bool.false_or]
      exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by simp [Function.comp, litTrue_P, beta_vb s inS (nb_lt hv hi), hS]⟩
  · have := h.ep2
    simp only [gen, List.any_cons, List.any_nil, litTrue_N, beta_vEP s inS (show 130 < 131 by decide) (show 3 < 4 by decide),
      Bool.or_false, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · simp only [validTag, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have := h.aT hv.1
    simp only [gen, List.any_cons, List.any_nil, litTrue_P, beta_vT s inS (show 0 < 512 by decide) (show 9 < 10 by decide)
      (show s.k < 11 by omega), Bool.or_false]
    unfold tcnt at this; simp [this]
  · simp only [validTag, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
    have := h.aT hv.1
    simp only [gen, List.any_cons, List.any_nil, litTrue_N, beta_vT s inS (show 0 < 512 by decide) (show 9 < 10 by decide)
      (show s.k + 1 < 11 by omega), Bool.or_false]
    unfold tcnt at this; simp [this]
  · simp only [validTag, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hv
    simp only [gen, List.any_cons, List.any_nil, litTrue_P, beta_vprof s inS (show isCen 0 = true by decide) hv.2, Bool.or_false]
    exact h.aH hv.1
  · simp only [validTag, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hv
    have hp := h.aP hv.1
    have h1 := cnt_all (posM s inS) (s.c + 1) (fun a ha => hp a (by omega) (by omega))
    have h2 := cnt_mono (posM s inS) (m := s.c + 1) 9 (by omega)
    simp only [gen, List.any_cons, List.any_nil, litTrue_P, beta_vPos s inS (show 9 < 10 by decide) (show s.c + 1 < 11 by omega),
      Bool.or_false]
    simp; omega
  · simp only [validTag, decide_eq_true_eq] at hv
    have := h.symT i hv
    simp only [gen]
    by_cases hk : i < s.k
    · simp only [hk, if_true, List.any_cons, List.any_nil, litTrue_N, beta_vb s inS (e_lt hv), this, Bool.or_false]
      simp; omega
    · simp only [hk, if_false, List.any_cons, List.any_nil, litTrue_P, beta_vb s inS (e_lt hv), this, Bool.or_false]
      simp; omega
  · simp only [validTag, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at hv
    obtain ⟨⟨hk, hac⟩, ha⟩ := hv
    simp only [gen, List.any_cons, List.any_nil, litTrue_P, beta_vpos s inS ha, Bool.or_false]
    exact h.aP hk a hac ha

end Semantic

/-! ### Every valid tag, and the refutation -/

theorem tag_sound (s : Spec) (inS : Nat → Bool) (h : Hyp s inS) (hs : specOK s = true) (t : Tag)
    (hv : validTag s t = true) : clauseTrue (beta s inS) (gen s t) := by
  cases t with
  | ctr k a b i j w => exact ctr_sound s inS k a b i j w hv
  | deg w d c => exact deg_sound s inS w d c hv
  | ep z c => exact ep_sound s inS z c hv
  | sq3 y k c => exact sq3_sound s inS y k c hv
  | sq0 y k c => exact sq0_sound s inS y k c hv
  | prof y p c => exact prof_sound s inS y p c hs hv
  | pos a c => exact pos_sound s inS a c hs hv
  | core C => exact core_sound s inS h C hv
  | long C B => exact long_sound s inS h C B hv
  | center => exact sem_sound s inS h _ (Or.inl rfl) hv
  | deg2 u a b c => exact sem_sound s inS h _ (Or.inr (Or.inl ⟨u, a, b, c, rfl⟩)) hv
  | nonisol u => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inl ⟨u, rfl⟩))) hv
  | ep2 => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) hv
  | aT => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) hv
  | aT1 => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) hv
  | aH => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))) hv
  | aV => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))) hv
  | symT i => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, rfl⟩))))))))) hv
  | symP a => exact sem_sound s inS h _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))))))))) hv

/-- A local claim checked by the kernel: valid tags whose clauses have a RUP refutation. -/
noncomputable def certOK (s : Spec) (tags : List Tag) (lemmas hints : List (List Nat)) : Bool :=
  specOK s && tags.all (validTag s) && checkB (tags.map (gen s)) lemmas hints

/-- The same check with the lemmas and hints packed by `unpack`. -/
noncomputable def certOKP (s : Spec) (tags : List Tag) (lemmas hints : List (Nat × Nat)) : Bool :=
  certOK s tags (lemmas.map (fun p => unpack p.1 p.2)) (hints.map (fun p => unpack p.1 p.2))

theorem refute (s : Spec) (inS : Nat → Bool) (h : Hyp s inS) (tags : List Tag) (lemmas hints : List (List Nat))
    (hc : certOK s tags lemmas hints = true) : False := by
  simp only [certOK, Bool.and_eq_true] at hc
  obtain ⟨⟨hs, hv⟩, hchk⟩ := hc
  obtain ⟨c, hcF, hcf⟩ := checkB_sound _ _ _ hchk (beta s inS)
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hcF
  exact hcf (tag_sound s inS h hs t (List.all_eq_true.mp hv t ht))


/-! ### Compact numbering for the RUP check

The kernel check is faster and smaller when the variables of one claim are renumbered `0, 1, 2, …`. The
certificate gives the renumbered clauses `D` and the table `V` from new to old numbers; `liftOK` checks that each
clause of `D`, read back through `V`, is exactly the clause of its tag. -/

noncomputable def lift (V : Trie Nat) (l : Nat) : Nat := 2 * V.get 0 (l / 2) + l % 2

noncomputable def liftOK (V : Trie Nat) : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | f :: fs, d :: ds => (d.map (lift V) == f) && liftOK V fs ds
  | _, _ => false

noncomputable def loadV : Nat → Trie Nat → List Nat → Trie Nat
  | _, t, [] => t
  | k, t, v :: vs => loadV (k + 1) (Trie.set 0 fuel t k v) vs

theorem litTrue_lift (a : Nat → Bool) (V : Trie Nat) (l : Nat) :
    litTrue a (lift V l) = litTrue (fun v => a (V.get 0 v)) l := by
  unfold litTrue lift
  have h1 : (2 * V.get 0 (l / 2) + l % 2) / 2 = V.get 0 (l / 2) := by omega
  have h2 : (2 * V.get 0 (l / 2) + l % 2) % 2 = l % 2 := by omega
  rw [h1, h2]

theorem liftOK_sound (V : Trie Nat) (a : Nat → Bool) : ∀ (F D : List (List Nat)), liftOK V F D = true →
    (∀ c ∈ F, clauseTrue a c) → ∀ d ∈ D, clauseTrue (fun v => a (V.get 0 v)) d
  | [], [], _, _, d, hd => by simp at hd
  | f :: fs, d :: ds, h, hF, d', hd' => by
    simp only [liftOK, Bool.and_eq_true, beq_iff_eq] at h
    rcases List.mem_cons.mp hd' with rfl | hd'
    · obtain ⟨l, hl, ht⟩ := hF f (by simp)
      rw [← h.1] at hl
      obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
      exact ⟨l', hl', by rw [← litTrue_lift]; exact ht⟩
    · exact liftOK_sound V a fs ds h.2 (fun c hc => hF c (by simp [hc])) d' hd'
  | [], _ :: _, h, _, _, _ => by simp [liftOK] at h
  | _ :: _, [], h, _, _, _ => by simp [liftOK] at h

/-- The check of one claim with compact numbering and packed data: `vmap` (new → old numbers), the renumbered
clauses `core` (one per tag, in order), the RUP `lemmas` and `hints`. -/
noncomputable def certOKD (s : Spec) (tags : List Tag) (vmap core lemmas hints : List (Nat × Nat)) : Bool :=
  specOK s && tags.all (validTag s) &&
    liftOK (loadV 0 .leaf (vmap.flatMap (fun p => unpack p.1 p.2))) (tags.map (gen s))
      (core.map (fun p => unpack p.1 p.2)) &&
    checkB (core.map (fun p => unpack p.1 p.2)) (lemmas.map (fun p => unpack p.1 p.2))
      (hints.map (fun p => unpack p.1 p.2))

theorem refuteD (s : Spec) (inS : Nat → Bool) (h : Hyp s inS) (tags : List Tag) (vmap core lemmas hints : List (Nat × Nat))
    (hc : certOKD s tags vmap core lemmas hints = true) : False := by
  simp only [certOKD, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨hs, hv⟩, hl⟩, hchk⟩ := hc
  have hF : ∀ c ∈ tags.map (gen s), clauseTrue (beta s inS) c := by
    intro c hc
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hc
    exact tag_sound s inS h hs t (List.all_eq_true.mp hv t ht)
  obtain ⟨c, hcD, hcf⟩ := checkB_sound _ _ _ hchk _
  exact hcf (liftOK_sound _ _ _ _ hl hF c hcD)

/-- A claim checked in chunks (`Q9.Rup.Chain`): its original clauses are the clauses of valid tags. -/
theorem refuteC (s : Spec) (inS : Nat → Bool) (h : Hyp s inS) (tags : List Tag) (lem : List (Nat × Nat))
    (chs : List Chunk) (hs : specOK s = true) (hc : Chain (validTag s) (gen s) tags lem chs 0)
    (hlast : lemAt lem (lem.length - 1) = []) (hpos : 0 < lem.length) : False :=
  chain_refute (validTag s) (gen s) tags lem chs hc hlast hpos (beta s inS)
    (fun t _ hv => tag_sound s inS h hs t hv)

theorem refuteP (s : Spec) (inS : Nat → Bool) (h : Hyp s inS) (tags : List Tag) (lemmas hints : List (Nat × Nat))
    (hc : certOKP s tags lemmas hints = true) : False := refute s inS h tags _ _ hc

end Q9.Enc

#print axioms Q9.Enc.refute
