module

public import Q9.Rup

@[expose] public section

/-!
# A faster RUP checker: the partial assignment is one natural number

Bit `l` of `A` is set when literal `l` is true. The kernel computes with large natural numbers natively, so a
lookup costs a shift and a remainder. Clauses are still kept in a `Trie` by index. `checkB_sound` shows that a
successful run means the clause set has no satisfying assignment.
-/
noncomputable section
namespace Q9.Rup

/-- 1: literal true, 2: literal false, 0: unassigned. -/
def litValB (A l : Nat) : Nat :=
  if (A >>> l) % 2 = 1 then 1 else if (A >>> neg l) % 2 = 1 then 2 else 0

def scanB (A : Nat) : List Nat → Option Nat → Res
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
    let w := litValB A l
    if w = 1 then .fail
    else if w = 2 then scanB A ls acc
    else match acc with
      | none => scanB A ls (some l)
      | some _ => .fail

def propB (F : Trie (List Nat)) (A : Nat) : List Nat → Bool
  | [] => false
  | h :: hs =>
    let c := F.get [] h
    if c.isEmpty then false else
    match scanB A c none with
    | .conflict => true
    | .unit u => propB F (A ||| (1 <<< u)) hs
    | .fail => false

/-! ### Kernel versions -/

/-- One shift per literal: bits `2v` and `2v+1` of `A` together. -/
def litValBF (A l : Nat) : Nat :=
  let w := (A >>> (2 * (l / 2))) % 4
  bif Nat.beq (l % 2) 0 then (bif Nat.beq (w % 2) 1 then 1 else bif Nat.blt 1 w then 2 else 0)
  else (bif Nat.blt 1 w then 1 else bif Nat.beq (w % 2) 1 then 2 else 0)

def scanBF (A : Nat) (c : List Nat) : Option Nat → Res :=
  List.rec (motive := fun _ => Option Nat → Res)
    (fun acc => match acc with | none => .conflict | some u => .unit u)
    (fun l _ ih acc =>
      let w := litValBF A l
      bif Nat.beq w 1 then .fail
      else bif Nat.beq w 2 then ih acc
      else match acc with
        | none => ih (some l)
        | some _ => .fail) c

def propBF (F : Trie (List Nat)) (A : Nat) (hs : List Nat) : Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => false)
    (fun h _ ih A =>
      let c := F.get [] h
      bif c.isEmpty then false else
      match scanBF A c none with
      | .conflict => true
      | .unit u => ih (A ||| (1 <<< u))
      | .fail => false) hs A

theorem shift_pair (A m : Nat) : (A >>> m) % 4 = (A >>> m) % 2 + 2 * ((A >>> (m + 1)) % 2) := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem litValBF_eq (A l : Nat) : litValBF A l = litValB A l := by
  unfold litValBF litValB neg
  have hp := shift_pair A (2 * (l / 2))
  by_cases hl : l % 2 = 0
  · have e1 : 2 * (l / 2) = l := by omega
    rw [e1] at hp ⊢
    have hn : (if l % 2 == 0 then l + 1 else l - 1) = l + 1 := by simp [hl]
    rw [hn]
    have ha : (A >>> l) % 2 = 0 ∨ (A >>> l) % 2 = 1 := by omega
    have hb : (A >>> (l + 1)) % 2 = 0 ∨ (A >>> (l + 1)) % 2 = 1 := by omega
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [hp, h1, h2, hl]
  · have hl1 : l % 2 = 1 := by omega
    have e1 : 2 * (l / 2) = l - 1 := by omega
    rw [e1] at hp ⊢; rw [show l - 1 + 1 = l by omega] at hp
    have hn : (if l % 2 == 0 then l + 1 else l - 1) = l - 1 := by simp [hl1]
    rw [hn]
    have ha : (A >>> (l - 1)) % 2 = 0 ∨ (A >>> (l - 1)) % 2 = 1 := by omega
    have hb : (A >>> l) % 2 = 0 ∨ (A >>> l) % 2 = 1 := by omega
    rcases ha with h1 | h1 <;> rcases hb with h2 | h2 <;> simp [hp, h1, h2, hl1]

theorem scanBF_eq (A : Nat) : ∀ (c : List Nat) (acc : Option Nat), scanBF A c acc = scanB A c acc := by
  intro c
  induction c with
  | nil => intro acc; cases acc <;> rfl
  | cons l ls ih =>
    intro acc
    show (bif Nat.beq (litValBF A l) 1 then Res.fail
      else bif Nat.beq (litValBF A l) 2 then scanBF A ls acc
      else match acc with | none => scanBF A ls (some l) | some _ => .fail) = _
    simp only [scanB, litValBF_eq, ih]
    by_cases h1 : litValB A l = 1
    · simp [h1]
    · by_cases h2 : litValB A l = 2
      · simp [h2]
      · cases acc <;> simp [h1, h2, ih]

theorem propBF_eq (F : Trie (List Nat)) : ∀ (hs : List Nat) (A : Nat), propBF F A hs = propB F A hs := by
  intro hs
  induction hs with
  | nil => intro A; rfl
  | cons h hs ih =>
    intro A
    show (bif (F.get [] h).isEmpty then false else
      match scanBF A (F.get [] h) none with
      | .conflict => true
      | .unit u => propBF F (A ||| (1 <<< u)) hs
      | .fail => false) = _
    simp only [propB, scanBF_eq, ih]
    by_cases he : (F.get [] h).isEmpty = true
    · simp [he]
    · simp only [he]
      cases scanB A (F.get [] h) none with
      | conflict => rfl
      | unit u => rfl
      | fail => rfl

def initB (c : List Nat) : Nat := c.foldl (fun A l => A ||| (1 <<< neg l)) 0

def runB (F : Trie (List Nat)) (k : Nat) : List (List Nat) → List (List Nat) → Bool
  | [], _ => false
  | _, [] => false
  | c :: cs, hs :: hss =>
    if k < bnd && propBF F (initB c) hs then
      (if c.isEmpty then true else runB (Trie.set [] fuel F k c) (k + 1) cs hss)
    else false

/-- `checkB F lemmas hints`: each lemma is RUP from the earlier clauses using its hints (indices into the
list `F ++ lemmas`), and the last lemma checked is the empty clause. -/
def checkB (F : List (List Nat)) (lemmas hints : List (List Nat)) : Bool :=
  F.length < bnd && F.all (fun c => !c.isEmpty) && runB (loadF 0 .leaf F).1 F.length lemmas hints

/-- Lists of numbers packed into one number each (base `2^18`, last entry lowest), to keep the files small and
quick to read. -/
def unpack (len n : Nat) : List Nat :=
  Nat.rec (motive := fun _ => List Nat) [] (fun i acc => ((n >>> (18 * i)) % 262144) :: acc) len

/-! ### Soundness -/

def ConsB (a : Nat → Bool) (A : Nat) : Prop := ∀ l, A.testBit l = true → litTrue a l = true

theorem testBit_iff (A l : Nat) : A.testBit l = true ↔ (A >>> l) % 2 = 1 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]; simp

theorem litValB_one {a A l} (h : ConsB a A) (hv : litValB A l = 1) : litTrue a l = true := by
  unfold litValB at hv
  by_cases h1 : (A >>> l) % 2 = 1
  · exact h l ((testBit_iff A l).mpr h1)
  · by_cases h2 : (A >>> neg l) % 2 = 1 <;> simp [h1, h2] at hv

theorem litValB_two {a A l} (h : ConsB a A) (hv : litValB A l = 2) : litTrue a l = false := by
  unfold litValB at hv
  by_cases h1 : (A >>> l) % 2 = 1
  · simp [h1] at hv
  · by_cases h2 : (A >>> neg l) % 2 = 1
    · have := h (neg l) ((testBit_iff A (neg l)).mpr h2)
      rw [neg_true] at this; cases ht : litTrue a l <;> simp_all
    · simp [h1, h2] at hv

theorem scanB_conflict {A} : ∀ (c : List Nat) (acc : Option Nat), scanB A c acc = .conflict →
    acc = none ∧ ∀ l ∈ c, litValB A l = 2 := by
  intro c
  induction c with
  | nil => intro acc h; cases acc <;> simp [scanB] at h ⊢
  | cons l ls ih =>
    intro acc h
    simp only [scanB] at h
    by_cases w1 : litValB A l = 1
    · simp [w1] at h
    · by_cases w2 : litValB A l = 2
      · simp [w2] at h
        have := ih acc h
        refine ⟨this.1, ?_⟩
        intro x hx
        cases hx with
        | head => exact w2
        | tail _ hx => exact this.2 x hx
      · simp [w1, w2] at h
        cases acc with
        | none => have := ih (some l) h; simp at this
        | some _ => simp at h

theorem scanB_unit {A u} : ∀ (c : List Nat) (acc : Option Nat), scanB A c acc = .unit u →
    ∀ l ∈ c, litValB A l = 2 ∨ l = u := by
  intro c
  induction c with
  | nil => intro acc h l hl; simp at hl
  | cons l ls ih =>
    intro acc h x hx
    simp only [scanB] at h
    by_cases w1 : litValB A l = 1
    · simp [w1] at h
    · by_cases w2 : litValB A l = 2
      · simp [w2] at h
        cases hx with
        | head => exact Or.inl w2
        | tail _ hx => exact ih acc h x hx
      · simp [w1, w2] at h
        cases acc with
        | none =>
          have hu : ∀ acc', scanB A ls acc' = .unit u → acc' = some l → u = l := by
            intro acc'
            clear ih hx h
            induction ls generalizing acc' with
            | nil => intro h1 h2; subst h2; simp [scanB] at h1; exact h1.symm
            | cons m ms ihm =>
              intro h1 h2
              simp only [scanB] at h1
              by_cases v1 : litValB A m = 1
              · simp [v1] at h1
              · by_cases v2 : litValB A m = 2
                · simp [v2] at h1; exact ihm acc' h1 h2
                · subst h2; simp [v1, v2] at h1
          cases hx with
          | head => exact Or.inr (hu _ h rfl).symm
          | tail _ hx => exact ih (some l) h x hx
        | some _ => simp at h

theorem assignB_cons {a A u} (h : ConsB a A) (hu : litTrue a u = true) : ConsB a (A ||| (1 <<< u)) := by
  intro l hl
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at hl
  by_cases hA : A.testBit l = true
  · exact h l hA
  · simp only [hA, Bool.false_or, decide_eq_true_eq] at hl
    subst hl; exact hu

theorem propB_sound {a F} (hF : Good a F) : ∀ (hs : List Nat) (A : Nat), ConsB a A →
    propB F A hs = true → False := by
  intro hs
  induction hs with
  | nil => intro A _ h; simp [propB] at h
  | cons h hs ih =>
    intro A hA hp
    simp only [propB] at hp
    by_cases he : (F.get [] h).isEmpty = true
    · simp [he] at hp
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hp
      have hne : F.get [] h ≠ [] := by intro h'; rw [h'] at he; simp at he
      obtain ⟨l, hl, hlt⟩ := hF h hne
      generalize hsc : scanB A (F.get [] h) none = r at hp
      cases r with
      | conflict =>
        have := (scanB_conflict _ _ hsc).2 l hl
        rw [litValB_two hA this] at hlt; simp at hlt
      | unit u =>
        have hlu := scanB_unit _ _ hsc l hl
        have hut : litTrue a u = true := by
          cases hlu with
          | inl h2 => rw [litValB_two hA h2] at hlt; simp at hlt
          | inr h2 => rw [← h2]; exact hlt
        exact ih _ (assignB_cons hA hut) hp
      | fail => simp at hp

theorem initB_cons {a} : ∀ (c : List Nat) (A : Nat), ConsB a A → (∀ l ∈ c, litTrue a l = false) →
    ConsB a (c.foldl (fun A l => A ||| (1 <<< neg l)) A) := by
  intro c
  induction c with
  | nil => intro A hA _; exact hA
  | cons l ls ih =>
    intro A hA hf
    simp only [List.foldl]
    apply ih
    · apply assignB_cons hA
      rw [neg_true, hf l (by simp)]; rfl
    · intro x hx; exact hf x (by simp [hx])

theorem rupB_sound {a F c hs} (hF : Good a F) (hp : propB F (initB c) hs = true) : clauseTrue a c := by
  apply Classical.byContradiction
  intro hn
  have hf : ∀ l ∈ c, litTrue a l = false := by
    intro l hl
    cases h : litTrue a l
    · rfl
    · exact absurd ⟨l, hl, h⟩ hn
  have hc : ConsB a (initB c) := by
    apply initB_cons c 0 _ hf
    intro l hl; simp at hl
  exact propB_sound hF hs _ hc hp

theorem runB_sound {a} : ∀ (lemmas hints : List (List Nat)) (F : Trie (List Nat)) (k : Nat),
    Good a F → runB F k lemmas hints = true → False := by
  intro lemmas
  induction lemmas with
  | nil => intro hints F k _ h; simp [runB] at h
  | cons c cs ih =>
    intro hints F k hF h
    cases hints with
    | nil => simp [runB] at h
    | cons hs hss =>
      simp only [runB] at h
      by_cases hg : (k < bnd && propBF F (initB c) hs) = true
      · simp only [hg, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hg
        obtain ⟨hk, hp⟩ := hg
        rw [propBF_eq] at hp
        have hct := rupB_sound hF hp
        by_cases hce : c.isEmpty = true
        · obtain ⟨l, hl, _⟩ := hct
          rw [List.isEmpty_iff] at hce; subst hce; simp at hl
        · simp only [hce, Bool.false_eq_true, ↓reduceIte] at h
          apply ih hss _ (k + 1) _ h
          intro n hn
          have hkb : k + 1 < 2 ^ fuel := by have := fuel_big; omega
          rw [Trie.get_set [] fuel F k n c hkb] at hn ⊢
          by_cases hnk : n = k
          · simp [hnk]; exact hct
          · simp [hnk] at hn ⊢; exact hF n hn
      · simp [hg] at h

theorem checkB_sound (F lemmas hints : List (List Nat)) (h : checkB F lemmas hints = true) : Unsat F := by
  intro a
  apply Classical.byContradiction
  intro hn
  have hall : ∀ c ∈ F, clauseTrue a c := by
    intro c hc
    apply Classical.byContradiction
    intro h'
    exact hn ⟨c, hc, h'⟩
  unfold checkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, _⟩, hrun⟩ := h
  have hG : Good a (loadF 0 .leaf F).1 := by
    apply loadF_good F 0 .leaf _ hall (by omega)
    intro n hn; simp [Trie.get_leaf] at hn
  exact runB_sound lemmas hints _ _ hG hrun

end Q9.Rup
end
