module

public import Q9.EncSound
public import Snake240Profile

@[expose] public section

/-!
# From a snake to the hypotheses of the local claims

A vertex `x` outside the snake and a permutation `σ` of the directions give coordinates on the cube: the number
`u < 512` stands for the vertex `phi x σ u`, which is `x` with the coordinates `σ i` flipped for the bits `i`
of `u`. `inS G x σ u` says whether that vertex is in the snake. This file shows that the counts `Q9.Enc`
computes from `inS` are the snake's own (`tcnt_eq`, `dcnt_eq`, …) and that `Hyp` holds (`hyp_of`).
-/
namespace Q9.Geo
open Q9.Enc LeapsInBounds.SnakeInTheBox LeapsInBounds.Proofs.HypercubeShell Snake240

local notation "Fl" => LeapsInBounds.Proofs.HypercubeShell.flip

/-! ### Coordinates -/

def phi (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9)) (u : Nat) : Fin 9 → Bool :=
  fun j => xor (x j) (u.testBit (σ.symm j))

theorem testBit_nb (u i k : Nat) : (nb u i).testBit k = xor (u.testBit k) (decide (i = k)) := by
  unfold nb
  rw [Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]

theorem phi_nb (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9)) (u : Nat) (i : Fin 9) :
    phi x σ (nb u i) = Fl (phi x σ u) (σ i) := by
  funext j
  unfold phi LeapsInBounds.Proofs.HypercubeShell.flip
  rw [testBit_nb]
  by_cases hj : j = σ i
  · subst hj; simp
  · have : ¬ ((i : Nat) = ((σ.symm j : Fin 9) : Nat)) := by
      intro h; apply hj
      have : i = σ.symm j := Fin.ext h
      rw [this]; simp
    simp [hj, this]

theorem phi_zero (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9)) : phi x σ 0 = x := by
  funext j; simp [phi]

theorem phi_e (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9)) (i : Fin 9) : phi x σ (e i) = Fl x (σ i) := by
  have : e i = nb 0 i := by unfold e nb; simp
  rw [this, phi_nb, phi_zero]

theorem testBit_big {u k : Nat} (hu : u < 512) (hk : 9 ≤ k) : u.testBit k = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le hu (by
    have : 2 ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    simpa using this)

theorem phi_inj (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9)) {u v : Nat} (hu : u < 512) (hv : v < 512)
    (h : phi x σ u = phi x σ v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 9
  · have := congrFun h (σ ⟨k, hk⟩)
    simp only [phi, Equiv.symm_apply_apply] at this
    cases hx : x (σ ⟨k, hk⟩) <;> simp_all
  · rw [testBit_big hu (by omega), testBit_big hv (by omega)]

section
variable (G : CubeSubgraph 9) (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9))

def inS (u : Nat) : Bool := decide (phi x σ u ∈ G.S)

/-! ### Counting over directions -/

theorem cnt_eq_card (f : Nat → Bool) : ∀ n, cnt f n = ((Finset.range n).filter (fun i => f i = true)).card
  | 0 => rfl
  | n + 1 => by
    rw [Finset.range_add_one, Finset.filter_insert]
    simp only [cnt, cnt_eq_card f n]
    by_cases h : f n = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem]
      simp
    · rw [if_neg h, if_neg h]; simp

theorem cnt9 (f : Nat → Bool) : cnt f 9 = (Finset.univ.filter (fun i : Fin 9 => f i = true)).card := by
  rw [cnt_eq_card]
  apply Finset.card_bij (fun i hi => (⟨i, by simpa using (Finset.mem_filter.mp hi).1⟩ : Fin 9))
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact (Finset.mem_filter.mp hi).2
  · intro i _ j _ h; simpa using congrArg Fin.val h
  · intro i hi
    refine ⟨i.val, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
    exact ⟨i.isLt, by simpa using hi⟩

/-- Counting over the directions of `u` is counting over the directions of `phi u`. -/
theorem cnt9_perm (P : (Fin 9 → Bool) → Prop) [DecidablePred P] (u : Nat) :
    cnt (fun i => decide (P (phi x σ (nb u i)))) 9 =
      (Finset.univ.filter (fun j : Fin 9 => P (Fl (phi x σ u) j))).card := by
  rw [cnt9]
  apply Finset.card_bij (fun i _ => σ i)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi ⊢
    rw [← phi_nb]; exact hi
  · intro i _ j _ h; exact σ.injective h
  · intro j hj
    refine ⟨σ.symm j, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
    rw [phi_nb]; simpa using hj

end

/-! ### The counts of `Q9.Enc` are the snake's -/

section Counts
variable (G : CubeSubgraph 9) (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9))

theorem notInS (w : Nat) : (!inS G x σ w) = decide (phi x σ w ∈ G.Y) := by
  simp [inS, CubeSubgraph.mem_Y]

theorem tcnt_eq (u : Nat) : tcnt (inS G x σ) u = G.yDeg (phi x σ u) := by
  unfold tcnt
  have : (fun i => !inS G x σ (nb u i)) = (fun i => decide (phi x σ (nb u i) ∈ G.Y)) := by
    funext i; exact notInS G x σ _
  rw [this, cnt9_perm x σ (fun w => w ∈ G.Y)]; rfl

theorem degM_eq (w d : Nat) : degM (inS G x σ) w d = decide (phi x σ w ∈ G.Y ∧ G.yDeg (phi x σ w) = d) := by
  unfold degM; rw [notInS, tcnt_eq]
  by_cases h1 : phi x σ w ∈ G.Y <;> by_cases h2 : G.yDeg (phi x σ w) = d <;> simp [h1, h2]

theorem dcnt_eq (u d : Nat) :
    (dcnt (inS G x σ) u d : Int) = count (actualProfile G (phi x σ u)) d := by
  unfold dcnt
  have : (fun i => degM (inS G x σ) (nb u i) d) =
      (fun i => decide (phi x σ (nb u i) ∈ G.Y ∧ G.yDeg (phi x σ (nb u i)) = d)) := by
    funext i; exact degM_eq G x σ _ d
  rw [this, cnt9_perm x σ (fun w => w ∈ G.Y ∧ G.yDeg w = d), profile_count_directional]
  unfold exteriorDirs
  rw [Finset.filter_filter]

theorem mem_E0_iff (z : Fin 9 → Bool) : z ∈ G.E0 ↔ z ∈ G.S ∧ G.yDeg z = 8 := by
  have hsy := G.sDeg_add_yDeg z
  constructor
  · intro hz
    have hS := G.E0_sub hz
    have hd := G.deg_eq z hS
    rw [if_pos hz, ← CubeSubgraph.sDeg_eq_adj] at hd
    exact ⟨hS, by omega⟩
  · rintro ⟨hS, hy⟩
    have hd := G.deg_eq z hS
    rw [← CubeSubgraph.sDeg_eq_adj] at hd
    by_contra hn
    rw [if_neg hn] at hd; omega

theorem epM_eq (w : Nat) : epM (inS G x σ) w = decide (phi x σ w ∈ G.E0) := by
  unfold epM; rw [tcnt_eq]
  have := mem_E0_iff G (phi x σ w)
  by_cases h1 : phi x σ w ∈ G.S <;> by_cases h2 : G.yDeg (phi x σ w) = 8 <;> simp_all [inS]

theorem ecnt_eq (u : Nat) : ecnt (inS G x σ) u = G.eps1 (phi x σ u) := by
  unfold ecnt
  have : (fun i => epM (inS G x σ) (nb u i)) = (fun i => decide (phi x σ (nb u i) ∈ G.E0)) := by
    funext i; exact epM_eq G x σ _
  rw [this, cnt9_perm x σ (fun w => w ∈ G.E0)]; rfl

end Counts

/-! ### Pairs of directions -/

def pairF (k : Nat) : Fin 9 × Fin 9 := (⟨pairA k % 9, Nat.mod_lt _ (by decide)⟩, ⟨pairB k % 9, Nat.mod_lt _ (by decide)⟩)

theorem pairs_ok : ∀ k < 36, pairA k < pairB k ∧ pairB k < 9 := by decide
theorem pairs_inj : ∀ k < 36, ∀ l < 36, pairA k = pairA l → pairB k = pairB l → k = l := by decide
theorem pairs_onto : ∀ a < 9, ∀ b < 9, a < b → ∃ k < 36, pairA k = a ∧ pairB k = b := by decide

theorem cnt_pairs (g : Fin 9 → Fin 9 → Prop) [∀ a b, Decidable (g a b)] :
    cnt (fun k => decide (g (pairF k).1 (pairF k).2)) 36 =
      (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ g p.1 p.2)).card := by
  rw [cnt_eq_card]
  apply Finset.card_bij (fun k _ => pairF k)
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq] at hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨?_, hk.2⟩
    have := pairs_ok k hk.1
    show pairA k % 9 < pairB k % 9
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; exact this.1
  · intro k hk l hl h
    simp only [Finset.mem_filter, Finset.mem_range] at hk hl
    have h1 := congrArg (fun p => p.1.val) h
    have h2 := congrArg (fun p => p.2.val) h
    simp only [pairF] at h1 h2
    have ok := pairs_ok k hk.1; have ol := pairs_ok l hl.1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1 h2
    exact pairs_inj k hk.1 l hl.1 h1 h2
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨k, hk, ha, hb⟩ := pairs_onto p.1 p.1.isLt p.2 p.2.isLt hp.1
    refine ⟨k, ?_, ?_⟩
    · have : pairF k = p := by
        simp only [pairF, ha, hb, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt p.2.isLt]
      simp only [Finset.mem_filter, Finset.mem_range, decide_eq_true_eq, this]
      exact ⟨hk, hp.2⟩
    · simp only [pairF, ha, hb, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt p.2.isLt]

theorem pair_split (g : Fin 9 → Fin 9 → Prop) [∀ a b, Decidable (g a b)] (hs : ∀ a b, g a b ↔ g b a) :
    (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ g p.1 p.2)).card =
      2 * (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ g p.1 p.2)).card := by
  have hu : Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ g p.1 p.2) =
      Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ g p.1 p.2) ∪
      Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.2 < p.1 ∧ g p.1 p.2) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · rintro ⟨hne, hg⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h, hg⟩
      · exact Or.inr ⟨h, hg⟩
    · rintro (⟨h, hg⟩ | ⟨h, hg⟩)
      · exact ⟨ne_of_lt h, hg⟩
      · exact ⟨ne_of_gt h, hg⟩
  have hd : Disjoint (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ g p.1 p.2))
      (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.2 < p.1 ∧ g p.1 p.2)) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact absurd h1.1 (not_lt_of_gt h2.1)
  have hsw : (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.2 < p.1 ∧ g p.1 p.2)).card =
      (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 < p.2 ∧ g p.1 p.2)).card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, (hs _ _).mp hp.2⟩
    · intro p _ q _ h; exact Prod.swap_injective h
    · intro p hp
      refine ⟨p.swap, ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨hp.1, (hs _ _).mp hp.2⟩
  rw [hu, Finset.card_union_of_disjoint hd, hsw]; ring

theorem pair_perm (σ : Equiv.Perm (Fin 9)) (g : Fin 9 → Fin 9 → Prop) [∀ a b, Decidable (g a b)] :
    (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ g (σ p.1) (σ p.2))).card =
      (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ g p.1 p.2)).card := by
  apply Finset.card_bij (fun p _ => (σ p.1, σ p.2))
  · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨fun h => hp.1 (σ.injective h), hp.2⟩
  · intro p _ q _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (σ.injective h.1) (σ.injective h.2)
  · intro p hp
    refine ⟨(σ.symm p.1, σ.symm p.2), ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hp ⊢
    exact ⟨fun h => hp.1 (σ.symm.injective h), hp.2⟩

/-- Counting pairs of directions at `u` is counting pairs at `phi u`. -/
theorem cnt_pairs_perm (σ : Equiv.Perm (Fin 9)) (g : Fin 9 → Fin 9 → Prop) [∀ a b, Decidable (g a b)]
    (hs : ∀ a b, g a b ↔ g b a) :
    cnt (fun k => decide (g (σ (pairF k).1) (σ (pairF k).2))) 36 =
      (Finset.univ.filter (fun p : Fin 9 × Fin 9 => p.1 ≠ p.2 ∧ g p.1 p.2)).card / 2 := by
  rw [cnt_pairs (fun a b => g (σ a) (σ b))]
  rw [← pair_perm σ g, pair_split (fun a b => g (σ a) (σ b)) (fun a b => hs _ _)]
  omega

section Counts2
variable (G : CubeSubgraph 9) (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9))

theorem pairF_val {k : Nat} (hk : k < 36) : ((pairF k).1 : Nat) = pairA k ∧ ((pairF k).2 : Nat) = pairB k := by
  have := pairs_ok k hk
  simp only [pairF]; exact ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩

theorem nb_pair (u k : Nat) (hk : k < 36) :
    phi x σ (nb u (pairA k)) = Fl (phi x σ u) (σ (pairF k).1) ∧
    phi x σ (nb u (pairB k)) = Fl (phi x σ u) (σ (pairF k).2) ∧
    phi x σ (nb (nb u (pairA k)) (pairB k)) = Fl (Fl (phi x σ u) (σ (pairF k).1)) (σ (pairF k).2) := by
  obtain ⟨h1, h2⟩ := pairF_val hk
  have e1 : pairA k = ((pairF k).1 : Nat) := h1.symm
  have e2 : pairB k = ((pairF k).2 : Nat) := h2.symm
  rw [e1, e2]
  simp only [phi_nb, and_self]

theorem q3cnt_eq (u : Nat) : q3cnt (inS G x σ) u = G.rCount (phi x σ u) := by
  unfold q3cnt
  have hf : ∀ k < 36, q3M (inS G x σ) u k = decide ((fun i j => Fl (phi x σ u) i ∈ G.S ∧ Fl (phi x σ u) j ∈ G.S ∧
      Fl (Fl (phi x σ u) i) j ∈ G.S) (σ (pairF k).1) (σ (pairF k).2)) := by
    intro k hk
    obtain ⟨a1, a2, a3⟩ := nb_pair x σ u k hk
    unfold q3M; simp only [inS, a1, a2, a3]
    by_cases b1 : Fl (phi x σ u) (σ (pairF k).1) ∈ G.S <;> by_cases b2 : Fl (phi x σ u) (σ (pairF k).2) ∈ G.S <;>
      by_cases b3 : Fl (Fl (phi x σ u) (σ (pairF k).1)) (σ (pairF k).2) ∈ G.S <;> simp [b1, b2, b3]
  have hc : ∀ (f g : Nat → Bool), (∀ k < 36, f k = g k) → cnt f 36 = cnt g 36 := by
    intro f g h
    have : ∀ n ≤ 36, cnt f n = cnt g n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih => simp only [cnt, ih (by omega), h n (by omega)]
    exact this 36 (le_refl _)
  rw [hc _ _ hf]
  have key := cnt_pairs_perm σ (fun i j => Fl (phi x σ u) i ∈ G.S ∧ Fl (phi x σ u) j ∈ G.S ∧
      Fl (Fl (phi x σ u) i) j ∈ G.S) (by intro a b; rw [flip_comm]; tauto)
  rw [key]
  · unfold CubeSubgraph.rCount CubeSubgraph.twoR; rfl

theorem q0cnt_eq (u : Nat) : q0cnt (inS G x σ) u = squareCount G (phi x σ u) := by
  unfold q0cnt
  have hf : ∀ k < 36, q0M (inS G x σ) u k = decide ((fun i j => Fl (phi x σ u) i ∈ G.Y ∧ Fl (phi x σ u) j ∈ G.Y ∧
      Fl (Fl (phi x σ u) i) j ∈ G.Y) (σ (pairF k).1) (σ (pairF k).2)) := by
    intro k hk
    obtain ⟨a1, a2, a3⟩ := nb_pair x σ u k hk
    unfold q0M; simp only [notInS, a1, a2, a3]
    by_cases b1 : Fl (phi x σ u) (σ (pairF k).1) ∈ G.Y <;> by_cases b2 : Fl (phi x σ u) (σ (pairF k).2) ∈ G.Y <;>
      by_cases b3 : Fl (Fl (phi x σ u) (σ (pairF k).1)) (σ (pairF k).2) ∈ G.Y <;> simp [b1, b2, b3]
  have hc : ∀ (f g : Nat → Bool), (∀ k < 36, f k = g k) → cnt f 36 = cnt g 36 := by
    intro f g h
    have : ∀ n ≤ 36, cnt f n = cnt g n := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih => simp only [cnt, ih (by omega), h n (by omega)]
    exact this 36 (le_refl _)
  rw [hc _ _ hf]
  have key := cnt_pairs_perm σ (fun i j => Fl (phi x σ u) i ∈ G.Y ∧ Fl (phi x σ u) j ∈ G.Y ∧
      Fl (Fl (phi x σ u) i) j ∈ G.Y) (by intro a b; rw [flip_comm]; tauto)
  rw [key]
  · unfold squareCount emptyPairs; rfl

end Counts2

/-! ### Profiles -/

/-- The vertex `w` is outside the snake and has profile `p`. -/
def AProf (G : CubeSubgraph 9) (w : Fin 9 → Bool) (p : Prof) : Prop :=
  w ∈ G.Y ∧ G.yDeg w = p.r ∧ actualProfile G w = p.K ∧ G.eps1 w = p.e ∧ G.rCount w = p.q ∧
    squareCount G w = p.t

section Prof
variable (G : CubeSubgraph 9) (x : Fin 9 → Bool) (σ : Equiv.Perm (Fin 9))

theorem dcnt_count (u d : Nat) : dcnt (inS G x σ) u d = (actualProfile G (phi x σ u)).count d := by
  have h := dcnt_eq G x σ u d
  unfold count at h
  rw [List.count_eq_length_filter]
  exact Int.ofNat.inj h

theorem profM_of (u : Nat) (p : Prof) (h : AProf G (phi x σ u) p) : profM (inS G x σ) u p = true := by
  obtain ⟨hY, hr, hK, he, hq, ht⟩ := h
  unfold profM
  have h1 : (!inS G x σ u) = true := by rw [notInS]; simpa using hY
  have h2 : tcnt (inS G x σ) u = p.r := by rw [tcnt_eq]; exact hr
  have h3 : (List.range 9).all (fun d0 => dcnt (inS G x σ) u (d0 + 1) == p.K.count (d0 + 1)) = true := by
    apply List.all_eq_true.mpr; intro d0 _; rw [dcnt_count, hK]; simp
  have h4 : ecnt (inS G x σ) u = p.e := by rw [ecnt_eq]; exact he
  have h5 : q3cnt (inS G x σ) u = p.q := by rw [q3cnt_eq]; exact hq
  have h6 : q0cnt (inS G x σ) u = p.t := by rw [q0cnt_eq]; exact ht
  simp [h1, h2, h3, h4, h5, h6]

end Prof

/-! ### The hypotheses of a local claim -/

theorem L3_nodup : L3.Nodup := by decide +kernel
theorem L3_len : L3.length = 130 := by decide +kernel

theorem sDeg_le_two (G : CubeSubgraph 9) {v : Fin 9 → Bool} (hv : v ∈ G.S) : G.sDeg v ≤ 2 := by
  rw [CubeSubgraph.sDeg_eq_adj, G.deg_eq v hv]; split <;> omega

theorem sDeg_pos (G : CubeSubgraph 9) {v : Fin 9 → Bool} (hv : v ∈ G.S) : 0 < G.sDeg v := by
  rw [CubeSubgraph.sDeg_eq_adj, G.deg_eq v hv]; split <;> omega

theorem hyp_of (G : CubeSubgraph 9) (hcard : G.S.card = 240) (hsn : G.isSnake = true)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (σ : Equiv.Perm (Fin 9)) (s : Spec)
    (hT : ∀ i : Fin 9, Fl x (σ i) ∈ G.S ↔ s.k ≤ i.val)
    (haT : s.kind = 0 → G.yDeg x = s.k)
    (haH : s.kind ≠ 0 → AProf G x (s.prof s.hid))
    (haP : s.kind ≠ 2 → ∀ a : Fin 9, a.val ≤ s.c → Fl x (σ a) ∈ G.Y ∧ ∃ p ∈ s.pset, AProf G (Fl x (σ a)) (s.prof p)) :
    Hyp s (inS G x σ) := by
  have hxS : x ∉ G.S := by simpa [CubeSubgraph.mem_Y] using hx
  refine ⟨?center, ?deg2, ?iso, ?ep2, ?closed, ?symT, ?aT, ?aH, ?aP⟩
  · simp [inS, phi_zero, hxS]
  · intro u _ a ha b hb c hc hab hbc hac hu h1 h2
    by_contra h3
    simp only [Bool.not_eq_false] at h3
    let A : Fin 9 := ⟨a, ha⟩; let B : Fin 9 := ⟨b, hb⟩; let C : Fin 9 := ⟨c, hc⟩
    have hv : phi x σ u ∈ G.S := of_decide_eq_true hu
    have hA : Fl (phi x σ u) (σ A) ∈ G.S := by rw [← phi_nb]; exact of_decide_eq_true h1
    have hB : Fl (phi x σ u) (σ B) ∈ G.S := by rw [← phi_nb]; exact of_decide_eq_true h2
    have hC : Fl (phi x σ u) (σ C) ∈ G.S := by rw [← phi_nb]; exact of_decide_eq_true h3
    have hAB : σ A ≠ σ B := fun h => hab (congrArg Fin.val (σ.injective h))
    have hBC : σ B ≠ σ C := fun h => hbc (congrArg Fin.val (σ.injective h))
    have hAC : σ A ≠ σ C := fun h => hac (congrArg Fin.val (σ.injective h))
    have hsub : ({σ A, σ B, σ C} : Finset (Fin 9)) ⊆ Finset.univ.filter (fun i => Fl (phi x σ u) i ∈ G.S) := by
      intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hi with rfl | rfl | rfl <;> assumption
    have h3c := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]), Finset.card_pair hBC] at h3c
    have := sDeg_le_two G hv
    unfold CubeSubgraph.sDeg at this
    omega
  · intro u _ hu
    have hv : phi x σ u ∈ G.S := of_decide_eq_true hu
    have hp := sDeg_pos G hv
    unfold CubeSubgraph.sDeg at hp
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨(σ.symm j).val, (σ.symm j).isLt, ?_⟩
    have : phi x σ (nb u (σ.symm j)) = Fl (phi x σ u) j := by rw [phi_nb]; simp
    simp only [inS]; rw [this]; exact decide_eq_true hj
  · rw [cnt_eq_card]
    have hsub : ((Finset.range 130).filter (fun i => epM (inS G x σ) (L3.getD i 0) = true)).image
        (fun i => phi x σ (L3.getD i 0)) ⊆ G.E0 := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      have := (Finset.mem_filter.mp hi).2
      rw [epM_eq] at this; exact of_decide_eq_true this
    have hinj : Set.InjOn (fun i => phi x σ (L3.getD i 0))
        ((Finset.range 130).filter (fun i => epM (inS G x σ) (L3.getD i 0) = true) : Set Nat) := by
      intro i hi j hj h
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_setOf_eq] at hi hj
      have e := phi_inj x σ (L3_lt i) (L3_lt j) h
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [L3_len]; exact hi.1),
        List.getElem?_eq_getElem (by rw [L3_len]; exact hj.1)] at e
      simp only [Option.getD_some] at e
      exact (List.Nodup.getElem_inj_iff L3_nodup).mp e
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, G.E0_card, hsn] at this
    simp only [ite_true] at this; omega
  · intro C hne hlen hlt hin hcl
    let T : Finset (Fin 9 → Bool) := C.toFinset.image (phi x σ)
    have hTS : T ⊆ G.S := by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact of_decide_eq_true (hin v (List.mem_toFinset.mp hv))
    have hTne : T.Nonempty := by
      obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil C hne
      exact ⟨phi x σ v, Finset.mem_image.mpr ⟨v, List.mem_toFinset.mpr hv, rfl⟩⟩
    have hTcl : ∀ v ∈ T, ∀ w ∈ G.S, Adj v w → w ∈ T := by
      intro v hv w hw hadj
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j, rfl⟩ := adj_iff_exists_flip.mp hadj
      have e : phi x σ (nb u (σ.symm j)) = Fl (phi x σ u) j := by rw [phi_nb]; simp
      have hS : inS G x σ (nb u (σ.symm j)) = true := by simp only [inS]; rw [e]; exact decide_eq_true hw
      have hm := hcl u (List.mem_toFinset.mp hu) (σ.symm j) (σ.symm j).isLt hS
      exact Finset.mem_image.mpr ⟨_, List.mem_toFinset.mpr hm, e⟩
    have hTeq := G.connected T hTS hTne hTcl
    have hc1 : T.card ≤ C.toFinset.card := Finset.card_image_le
    have hc2 : C.toFinset.card ≤ C.length := List.toFinset_card_le C
    rw [hTeq, hcard] at hc1
    omega
  · intro i hi
    have := hT ⟨i, hi⟩
    simp only [inS]
    have e : phi x σ (e i) = Fl x (σ ⟨i, hi⟩) := phi_e x σ ⟨i, hi⟩
    rw [e]
    by_cases h : s.k ≤ i
    · simp [this.mpr h, h]
    · have : Fl x (σ ⟨i, hi⟩) ∉ G.S := fun h' => h (this.mp h')
      simp [h, this]
  · intro hk; rw [tcnt_eq, phi_zero]; exact haT hk
  · intro hk; apply profM_of; rw [phi_zero]; exact haH hk
  · intro hk a ha ha9
    obtain ⟨hY, p, hp, hap⟩ := haP hk ⟨a, ha9⟩ ha
    have e : phi x σ (e a) = Fl x (σ ⟨a, ha9⟩) := phi_e x σ ⟨a, ha9⟩
    unfold posM
    simp only [Bool.and_eq_true, List.any_eq_true]
    refine ⟨?_, p, hp, ?_⟩
    · rw [notInS, e]; exact decide_eq_true hY
    · apply profM_of; rw [e]; exact hap

/-! ### Choosing the coordinates -/

theorem exists_perm (Ext Cnt : Finset (Fin 9)) (hsub : Cnt ⊆ Ext) :
    ∃ σ : Equiv.Perm (Fin 9), (∀ i : Fin 9, σ i ∈ Ext ↔ i.val < Ext.card) ∧
      (∀ i : Fin 9, i.val < Cnt.card → σ i ∈ Cnt) := by
  let L1 := Cnt.toList
  let L2 := (Ext \ Cnt).toList
  let L3' := (Finset.univ \ Ext).toList
  let L := L1 ++ L2 ++ L3'
  have hl1 : L1.length = Cnt.card := Finset.length_toList _
  have hl2 : L2.length = (Ext \ Cnt).card := Finset.length_toList _
  have hl3 : L3'.length = (Finset.univ \ Ext).card := Finset.length_toList _
  have hc2 : (Ext \ Cnt).card = Ext.card - Cnt.card := Finset.card_sdiff_of_subset hsub
  have hc3 : (Finset.univ \ Ext).card = 9 - Ext.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _)]; simp
  have hcE : Ext.card ≤ 9 := by simpa using Finset.card_le_univ Ext
  have hcC : Cnt.card ≤ Ext.card := Finset.card_le_card hsub
  have hlen : L.length = 9 := by simp only [L, List.length_append, hl1, hl2, hl3, hc2, hc3]; omega
  have hnd : L.Nodup := by
    simp only [L, List.nodup_append]
    refine ⟨⟨Finset.nodup_toList _, Finset.nodup_toList _, ?_⟩, Finset.nodup_toList _, ?_⟩
    · intro a ha b hb hab; subst hab
      simp only [L1, L2, Finset.mem_toList, Finset.mem_sdiff] at ha hb; exact hb.2 ha
    · intro a ha b hb hab; subst hab
      simp only [L1, L2, L3', List.mem_append, Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and] at ha hb
      rcases ha with ha | ha
      · exact hb (hsub ha)
      · exact hb ha.1
  let f : Fin 9 → Fin 9 := fun i => L[i.val]'(by rw [hlen]; exact i.isLt)
  have hf : Function.Injective f := by
    intro i j h
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnd).mp h)
  have hbij : Function.Bijective f := Finite.injective_iff_bijective.mp hf
  refine ⟨Equiv.ofBijective f hbij, ?_, ?_⟩
  · intro i
    show f i ∈ Ext ↔ _
    simp only [f, L]
    by_cases h1 : i.val < L1.length
    · rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left h1]
      have hm := List.getElem_mem h1
      simp only [L1, Finset.mem_toList] at hm
      exact ⟨fun _ => by omega, fun _ => hsub hm⟩
    · by_cases h2 : i.val < L1.length + L2.length
      · rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_right (by omega)]
        have hm := List.getElem_mem (l := L2) (n := i.val - L1.length) (by omega)
        simp only [L2, Finset.mem_toList, Finset.mem_sdiff] at hm
        exact ⟨fun _ => by omega, fun _ => hm.1⟩
      · rw [List.getElem_append_right (by simp only [List.length_append]; omega)]
        have hm := List.getElem_mem (l := L3') (n := i.val - (L1 ++ L2).length) (by
          simp only [List.length_append]; have := i.isLt; omega)
        simp only [L3', Finset.mem_toList, Finset.mem_sdiff, Finset.mem_univ, true_and] at hm
        exact ⟨fun h => absurd h hm, fun h => by omega⟩
  · intro i hi
    show f i ∈ Cnt
    simp only [f, L]
    rw [List.getElem_append_left (by simp only [List.length_append]; omega), List.getElem_append_left (by omega)]
    have hm := List.getElem_mem (l := L1) (n := i.val) (by omega)
    exact Finset.mem_toList.mp hm

/-! ### The local claims for a snake with 240 vertices -/

open Classical in
/-- Outside neighbours of `x` (by direction) whose profile is one of `s.prof p`, `p ∈ s.pset`. -/
noncomputable def counted (G : CubeSubgraph 9) (s : Spec) (x : Fin 9 → Bool) : Finset (Fin 9) :=
  (exteriorDirs G x).filter (fun j => ∃ p ∈ s.pset, AProf G (Fl x j) (s.prof p))

theorem ext_iff_dir (G : CubeSubgraph 9) (x : Fin 9 → Bool) (j : Fin 9) : j ∈ exteriorDirs G x ↔ Fl x j ∈ G.Y := by
  simp [exteriorDirs]

theorem in_S_iff (G : CubeSubgraph 9) (w : Fin 9 → Bool) (i k : Nat) (h : w ∈ G.Y ↔ i < k) : w ∈ G.S ↔ k ≤ i := by
  have hY : w ∈ G.Y ↔ w ∉ G.S := CubeSubgraph.mem_Y G
  by_cases hS : w ∈ G.S
  · have : ¬ i < k := fun hi => (hY.mp (h.mpr hi)) hS
    exact ⟨fun _ => by omega, fun _ => hS⟩
  · have : i < k := h.mp (hY.mpr hS)
    exact ⟨fun h' => absurd h' hS, fun h' => by omega⟩

theorem claim_cap (G : CubeSubgraph 9) (hcard : G.S.card = 240) (hsn : G.isSnake = true) (s : Spec)
    (hcert : ∀ inS, Hyp s inS → False) (hkind : s.kind ≠ 2)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) (hk : G.yDeg x = s.k) (hH : s.kind ≠ 0 → AProf G x (s.prof s.hid)) :
    (counted G s x).card ≤ s.c := by
  classical
  by_contra hn
  have hsub : counted G s x ⊆ exteriorDirs G x := by unfold counted; exact Finset.filter_subset _ _
  obtain ⟨σ, h1, h2⟩ := exists_perm (exteriorDirs G x) (counted G s x) hsub
  apply hcert (inS G x σ)
  apply hyp_of G hcard hsn x hx σ s
  · intro i
    have := h1 i
    rw [exteriorDirs_card, hk, ext_iff_dir] at this
    exact in_S_iff G _ _ _ this
  · intro _; exact hk
  · exact hH
  · intro _ a ha
    have hm := h2 a (by omega)
    unfold counted at hm
    rw [Finset.mem_filter, ext_iff_dir] at hm
    exact hm

theorem claim_excl (G : CubeSubgraph 9) (hcard : G.S.card = 240) (hsn : G.isSnake = true) (s : Spec)
    (hcert : ∀ inS, Hyp s inS → False) (hkind : s.kind = 2) (hkr : s.k = (s.prof s.hid).r)
    (x : Fin 9 → Bool) (hx : x ∈ G.Y) : ¬ AProf G x (s.prof s.hid) := by
  intro hH
  obtain ⟨σ, h1, _⟩ := exists_perm (exteriorDirs G x) ∅ (Finset.empty_subset _)
  apply hcert (inS G x σ)
  apply hyp_of G hcard hsn x hx σ s
  · intro i
    have := h1 i
    rw [exteriorDirs_card, hH.2.1, ← hkr, ext_iff_dir] at this
    exact in_S_iff G _ _ _ this
  · intro h; rw [hkind] at h; exact absurd h (by decide)
  · intro _; exact hH
  · intro h; exact absurd hkind h

end Q9.Geo
