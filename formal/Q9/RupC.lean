module

public import Q9.RupB

@[expose] public section

/-!
# Checking a RUP proof in pieces

The Lean kernel keeps the terms of one check in memory, so a long proof is checked in chunks, each its own
theorem. A chunk covers the lemmas `st, …, en-1`. It names the earlier clauses its hints use (`ctxT`: positions
of original clauses, `ctxL`: positions of earlier lemmas), fetches them, and checks its lemmas against them with
local hint numbers. `chunk_sound`: if the original clauses and the lemmas before `st` are true, so are the lemmas
of the chunk.
-/
noncomputable section
namespace Q9.Rup

/-! ### Checking lemmas without a final empty clause -/

def runC (F : Trie (List Nat)) (k : Nat) : List (List Nat) → List (List Nat) → Bool
  | [], [] => true
  | c :: cs, hs :: hss => k < bnd && propBF F (initB c) hs && runC (Trie.set [] fuel F k c) (k + 1) cs hss
  | _, _ => false

theorem runC_sound {a} : ∀ (lemmas hints : List (List Nat)) (F : Trie (List Nat)) (k : Nat),
    Good a F → runC F k lemmas hints = true → ∀ c ∈ lemmas, clauseTrue a c := by
  intro lemmas
  induction lemmas with
  | nil => intro _ _ _ _ _ c hc; simp at hc
  | cons c cs ih =>
    intro hints F k hF h
    cases hints with
    | nil => simp [runC] at h
    | cons hs hss =>
      simp only [runC, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hk, hp⟩, hr⟩ := h
      rw [propBF_eq] at hp
      have hct := rupB_sound hF hp
      have hG : Good a (Trie.set [] fuel F k c) := by
        intro n hn
        have hkb : k + 1 < 2 ^ fuel := by have := fuel_big; omega
        rw [Trie.get_set [] fuel F k n c hkb] at hn ⊢
        by_cases hnk : n = k
        · simp [hnk]; exact hct
        · simp [hnk] at hn ⊢; exact hF n hn
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hct
      · exact ih hss _ (k + 1) hG hr d hd

theorem blt_false {a b : Nat} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hb : Nat.blt a b
  · rfl
  · exact absurd (Nat.blt_eq.mp hb) h

theorem beq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-! ### Fetching clauses by position, in one pass -/

/-- Walk `xs` (position `k` onwards) and return `f x` for each position in the increasing list `want`; the flag
says that every wanted position was found and passed `ok`. -/
def fetch {α : Type} (ok : α → Bool) (f : α → List Nat) (xs : List α) : List Nat → Nat → Bool × List (List Nat) :=
  List.rec (motive := fun _ => List Nat → Nat → Bool × List (List Nat))
    (fun want _ => (want.isEmpty, []))
    (fun x _ ih want k =>
      match want with
      | [] => (true, [])
      | w :: ws =>
        bif Nat.beq w k then
          let r := ih ws (k + 1)
          (ok x && r.1, f x :: r.2)
        else ih (w :: ws) (k + 1)) xs

theorem fetch_sound {α : Type} (ok : α → Bool) (f : α → List Nat) : ∀ (xs : List α) (want : List Nat) (k : Nat),
    (fetch ok f xs want k).1 = true → ∀ c ∈ (fetch ok f xs want k).2,
      ∃ i ∈ want, k ≤ i ∧ i < k + xs.length ∧ ∃ x, xs[i - k]? = some x ∧ ok x = true ∧ c = f x := by
  intro xs
  induction xs with
  | nil => intro want k _ c hc; simp [fetch] at hc
  | cons x xs ih =>
    intro want k h c hc
    cases want with
    | nil =>
      have e : fetch ok f (x :: xs) [] k = (true, []) := rfl
      rw [e] at hc; simp at hc
    | cons w ws =>
      by_cases hw : w = k
      · subst hw
        have e : fetch ok f (x :: xs) (w :: ws) w =
            (ok x && (fetch ok f xs ws (w + 1)).1, f x :: (fetch ok f xs ws (w + 1)).2) := by
          show (bif Nat.beq w w then _ else _) = _
          simp only [Nat.beq_refl, cond_true]; rfl
        rw [e] at h hc
        simp only [Bool.and_eq_true] at h
        rcases List.mem_cons.mp hc with rfl | hc
        · exact ⟨w, by simp, Nat.le_refl _, by simp, x, by simp, h.1, rfl⟩
        · obtain ⟨i, hiw, hi1, hi2, y, hy, hok, rfl⟩ := ih ws (w + 1) h.2 c hc
          refine ⟨i, by simp [hiw], by omega, by simp; omega, y, ?_, hok, rfl⟩
          have : i - w = (i - (w + 1)) + 1 := by omega
          rw [this]; simpa using hy
      · have e : fetch ok f (x :: xs) (w :: ws) k = fetch ok f xs (w :: ws) (k + 1) := by
          show (bif Nat.beq w k then _ else _) = _
          have : Nat.beq w k = false := beq_false hw
          rw [this]; rfl
        rw [e] at h hc
        obtain ⟨i, hiw, hi1, hi2, y, hy, hok, rfl⟩ := ih (w :: ws) (k + 1) h c hc
        refine ⟨i, hiw, by omega, by simp; omega, y, ?_, hok, rfl⟩
        have : i - k = (i - (k + 1)) + 1 := by omega
        rw [this]; simpa using hy

/-- The packed lemma at position `i`. -/
def lemAt (lem : List (Nat × Nat)) (i : Nat) : List Nat := unpack (lem.getD i (0, 0)).1 (lem.getD i (0, 0)).2

/-- Positions `st, …, en-1` of a list, in one pass. -/
def slice {α : Type} (xs : List α) (st en : Nat) : List α :=
  List.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun x _ ih k => bif Nat.blt k st then ih (k + 1) else bif Nat.blt k en then x :: ih (k + 1) else []) xs 0

theorem slice_go {α : Type} (st en : Nat) : ∀ (xs : List α) (k : Nat) (y : α),
    y ∈ List.rec (motive := fun _ => Nat → List α) (fun _ => [])
      (fun x _ ih k => bif Nat.blt k st then ih (k + 1) else bif Nat.blt k en then x :: ih (k + 1) else []) xs k →
    ∃ i, xs[i]? = some y ∧ st ≤ k + i ∧ k + i < en := by
  intro xs
  induction xs with
  | nil => intro k y h; simp at h
  | cons x xs ih =>
    intro k y h
    simp only at h
    by_cases h1 : k < st
    · simp only [Nat.blt_eq.mpr h1, cond_true] at h
      obtain ⟨i, hi, h2, h3⟩ := ih (k + 1) y h
      exact ⟨i + 1, by simpa using hi, by omega, by omega⟩
    · have hb : Nat.blt k st = false := blt_false (by omega)
      simp only [hb, cond_false] at h
      by_cases h2 : k < en
      · simp only [Nat.blt_eq.mpr h2, cond_true] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact ⟨0, by simp, by omega, by omega⟩
        · obtain ⟨i, hi, h3, h4⟩ := ih (k + 1) y h
          exact ⟨i + 1, by simpa using hi, by omega, by omega⟩
      · have hb2 : Nat.blt k en = false := blt_false (by omega)
        simp [hb2] at h

theorem slice_go_mem {α : Type} (st en : Nat) (y : α) : ∀ (xs : List α) (k i : Nat), xs[i]? = some y →
    st ≤ k + i → k + i < en →
    y ∈ List.rec (motive := fun _ => Nat → List α) (fun _ => [])
      (fun x _ ih k => bif Nat.blt k st then ih (k + 1) else bif Nat.blt k en then x :: ih (k + 1) else []) xs k := by
  intro xs
  induction xs with
  | nil => intro k i h; simp at h
  | cons x xs ih =>
    intro k i h h1 h2
    simp only
    cases i with
    | zero =>
      simp at h; subst h
      have hb : Nat.blt k st = false := blt_false (by omega)
      simp [hb, Nat.blt_eq.mpr (show k < en by omega)]
    | succ i =>
      simp at h
      by_cases hk : k < st
      · simp only [Nat.blt_eq.mpr hk, cond_true]
        exact ih (k + 1) i h (by omega) (by omega)
      · have hb : Nat.blt k st = false := blt_false (by omega)
        simp only [hb, cond_false, Nat.blt_eq.mpr (show k < en by omega), cond_true]
        exact List.mem_cons_of_mem _ (ih (k + 1) i h (by omega) (by omega))

theorem mem_slice {α : Type} (xs : List α) (st en : Nat) (y : α) (h : y ∈ slice xs st en) :
    ∃ i, xs[i]? = some y ∧ st ≤ i ∧ i < en := by
  obtain ⟨i, hi, h1, h2⟩ := slice_go st en xs 0 y h
  exact ⟨i, hi, by omega, by omega⟩

/-! ### Chunks -/

structure Chunk where
  ctxT : List (Nat × Nat)
  ctxL : List (Nat × Nat)
  st : Nat
  en : Nat
  hints : List (Nat × Nat)

def unpackAll (xs : List (Nat × Nat)) : List Nat := xs.flatMap (fun p => unpack p.1 p.2)

/-- One chunk of the proof of a claim whose original clauses are `orig` (with a validity test `ok` and a clause
`f`) and whose packed lemmas are `lem`. -/
def chunkOK {α : Type} (ok : α → Bool) (f : α → List Nat) (orig : List α) (lem : List (Nat × Nat))
    (ch : Chunk) : Bool :=
  let rT := fetch ok f orig (unpackAll ch.ctxT) 0
  let rL := fetch (fun _ => true) (fun p => unpack p.1 p.2) lem (unpackAll ch.ctxL) 0
  let F := rT.2 ++ rL.2
  rT.1 && rL.1 && (unpackAll ch.ctxL).all (fun i => Nat.blt i ch.st) && Nat.blt (F.length + lem.length) bnd &&
    F.all (fun c => !c.isEmpty) &&
    runC (loadF 0 .leaf F).1 F.length ((slice lem ch.st ch.en).map (fun p => unpack p.1 p.2))
      (ch.hints.map (fun p => unpack p.1 p.2))

theorem fetch_list_mem {α : Type} (ok : α → Bool) (f : α → List Nat) (xs : List α) (want : List Nat)
    (h : (fetch ok f xs want 0).1 = true) (c : List Nat) (hc : c ∈ (fetch ok f xs want 0).2) :
    ∃ x ∈ xs, ok x = true ∧ c = f x := by
  obtain ⟨i, _, _, hi, x, hx, hok, rfl⟩ := fetch_sound ok f xs want 0 h c hc
  exact ⟨x, List.mem_of_getElem? (by simpa using hx), hok, rfl⟩

theorem chunk_sound {α : Type} (ok : α → Bool) (f : α → List Nat) (orig : List α) (lem : List (Nat × Nat))
    (ch : Chunk) (h : chunkOK ok f orig lem ch = true) (a : Nat → Bool)
    (hO : ∀ x ∈ orig, ok x = true → clauseTrue a (f x))
    (hL : ∀ i < ch.st, i < lem.length → clauseTrue a (lemAt lem i)) :
    ∀ i, ch.st ≤ i → i < ch.en → i < lem.length → clauseTrue a (lemAt lem i) := by
  simp only [chunkOK, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.not_eq_true',
    List.isEmpty_eq_false_iff] at h
  obtain ⟨⟨⟨⟨⟨hT, hLf⟩, hctx⟩, hb⟩, hne⟩, hrun⟩ := h
  have hF : ∀ c ∈ (fetch ok f orig (unpackAll ch.ctxT) 0).2 ++
      (fetch (fun _ => true) (fun p => unpack p.1 p.2) lem (unpackAll ch.ctxL) 0).2, clauseTrue a c := by
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · obtain ⟨x, hx, hok, rfl⟩ := fetch_list_mem ok f orig _ hT c hc
      exact hO x hx hok
    · obtain ⟨i, hin, _, hi, p, hp, _, rfl⟩ := fetch_sound _ _ lem _ 0 hLf c hc
      have := hL i (hctx i hin) (by omega)
      unfold lemAt at this
      rw [List.getD_eq_getElem?_getD] at this
      simp only [Nat.sub_zero] at hp
      rw [hp] at this; exact this
  have hG := loadF_good _ 0 .leaf (by intro n hn; simp [Trie.get_leaf] at hn) hF (by omega)
  have hall := runC_sound _ _ _ _ hG hrun
  intro i h1 h2 h3
  apply hall
  apply List.mem_map.mpr
  refine ⟨lem.getD i (0, 0), ?_, rfl⟩
  have hm := slice_go_mem ch.st ch.en (lem.getD i (0, 0)) lem 0 i
    (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3]; simp) (by omega) (by omega)
  exact hm

/-- A list of chunks that covers the lemmas `st, …, L-1` in order. -/
def Chain {α : Type} (ok : α → Bool) (f : α → List Nat) (orig : List α) (lem : List (Nat × Nat)) :
    List Chunk → Nat → Prop
  | [], st => st = lem.length
  | ch :: chs, st => ch.st = st ∧ chunkOK ok f orig lem ch = true ∧ Chain ok f orig lem chs ch.en

theorem chain_nil {α : Type} {ok : α → Bool} {f : α → List Nat} {orig : List α} {lem : List (Nat × Nat)} {st : Nat}
    (h : st = lem.length) : Chain ok f orig lem [] st := h

theorem chain_cons {α : Type} {ok : α → Bool} {f : α → List Nat} {orig : List α} {lem : List (Nat × Nat)}
    {ch : Chunk} {chs : List Chunk} {st : Nat} (h1 : ch.st = st) (h2 : chunkOK ok f orig lem ch = true)
    (h3 : Chain ok f orig lem chs ch.en) : Chain ok f orig lem (ch :: chs) st := ⟨h1, h2, h3⟩

theorem chain_sound {α : Type} (ok : α → Bool) (f : α → List Nat) (orig : List α) (lem : List (Nat × Nat))
    (a : Nat → Bool) (hO : ∀ x ∈ orig, ok x = true → clauseTrue a (f x)) :
    ∀ (chs : List Chunk) (st : Nat), Chain ok f orig lem chs st →
      (∀ i < st, i < lem.length → clauseTrue a (lemAt lem i)) → ∀ i < lem.length, clauseTrue a (lemAt lem i) := by
  intro chs
  induction chs with
  | nil => intro st h hL i hi; simp only [Chain] at h; exact hL i (by omega) hi
  | cons ch chs ih =>
    intro st h hL
    obtain ⟨hst, hok, hrest⟩ := h
    apply ih ch.en hrest
    intro i hi hil
    by_cases his : i < st
    · exact hL i his hil
    · exact chunk_sound ok f orig lem ch hok a hO (by rw [hst]; exact hL) i (by omega) hi hil

/-- The whole proof: the chunks cover all lemmas and the last lemma is the empty clause. -/
theorem chain_refute {α : Type} (ok : α → Bool) (f : α → List Nat) (orig : List α) (lem : List (Nat × Nat))
    (chs : List Chunk) (h : Chain ok f orig lem chs 0) (hlast : lemAt lem (lem.length - 1) = [])
    (hpos : 0 < lem.length) (a : Nat → Bool) (hO : ∀ x ∈ orig, ok x = true → clauseTrue a (f x)) : False := by
  have := chain_sound ok f orig lem a hO chs 0 h (fun i hi => absurd hi (Nat.not_lt_zero _)) (lem.length - 1)
    (by omega)
  rw [hlast] at this
  obtain ⟨l, hl, _⟩ := this
  simp at hl

end Q9.Rup
end
