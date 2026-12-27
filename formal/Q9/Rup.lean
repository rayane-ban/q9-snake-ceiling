module


@[expose] public section

/-!
# A RUP proof checker that the Lean kernel can run

Literals are natural numbers: `2*v` is variable `v`, `2*v+1` its negation. A clause is a list of literals.
The checker keeps the known clauses and a partial assignment in binary tries indexed by `Nat`, so the
kernel can run it with `decide +kernel`. `check_sound` shows that a successful run means the clause set
has no satisfying assignment.
-/
noncomputable section
namespace Q9.Rup

/-! ### Tries indexed by `Nat` -/

inductive Trie (α : Type) where
  | leaf
  | node (v : α) (l r : Trie α)

namespace Trie
variable {α : Type}

def get (d : α) (t : Trie α) : Nat → α :=
  Trie.rec (motive := fun _ => Nat → α) (fun _ => d)
    (fun v _ _ gl gr n => bif Nat.beq n 0 then v else bif Nat.beq (n % 2) 1 then gl (n / 2) else gr ((n - 2) / 2)) t

theorem get_node (d : α) (v : α) (l r : Trie α) (n : Nat) : (Trie.node v l r).get d n =
    if n = 0 then v else if n % 2 = 1 then l.get d (n / 2) else r.get d ((n - 2) / 2) := by
  show (bif Nat.beq n 0 then v else bif Nat.beq (n % 2) 1 then l.get d (n / 2) else r.get d ((n - 2) / 2)) = _
  by_cases h0 : n = 0
  · simp [h0]
  · by_cases h1 : n % 2 = 1
    · simp [h0, h1, Nat.beq_eq_true_eq]
    · simp [h0, h1, Nat.beq_eq_true_eq]

def set (d : α) : Nat → Trie α → Nat → α → Trie α
  | 0, t, _, _ => t
  | f + 1, t, n, x =>
    let (v, l, r) := match t with
      | .leaf => (d, Trie.leaf, Trie.leaf)
      | .node v l r => (v, l, r)
    bif Nat.beq n 0 then .node x l r
    else bif Nat.beq (n % 2) 1 then .node v (set d f l (n / 2) x) r
    else .node v l (set d f r ((n - 2) / 2) x)

theorem get_leaf (d : α) (n : Nat) : (Trie.leaf : Trie α).get d n = d := by
  cases n <;> rfl

theorem get_set (d : α) (f : Nat) : ∀ (t : Trie α) (n m : Nat) (x : α), n + 1 < 2 ^ f →
    (set d f t n x).get d m = if m = n then x else t.get d m := by
  induction f with
  | zero => intro t n m x h; simp at h
  | succ f ih =>
    intro t n m x hn
    have key : ∀ (v : α) (l r : Trie α), (set d (f+1) t n x) =
        (if n = 0 then .node x l r
         else if n % 2 = 1 then .node v (set d f l (n / 2) x) r
         else .node v l (set d f r ((n - 2) / 2) x)) →
        (t.get d m = (Trie.node v l r).get d m) →
        (set d (f+1) t n x).get d m = if m = n then x else t.get d m := by
      intro v l r hs hg
      rw [hs, hg]
      have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
      by_cases h0 : n = 0
      · subst h0; simp only [↓reduceIte, get_node]
        by_cases hm : m = 0 <;> simp [hm]
      · by_cases hodd : n % 2 = 1
        · have hb : n / 2 + 1 < 2 ^ f := by omega
          simp only [h0, hodd, ↓reduceIte, get_node]
          by_cases hm0 : m = 0
          · subst hm0; simp; omega
          · simp only [hm0, ↓reduceIte]
            by_cases hmo : m % 2 = 1
            · simp only [hmo, ↓reduceIte]
              rw [ih l (n / 2) (m / 2) x hb]
              by_cases hmn : m = n
              · subst hmn; simp
              · have : m / 2 ≠ n / 2 := by omega
                simp [this, hmn]
            · simp only [hmo, ↓reduceIte]
              have : m ≠ n := by omega
              simp [this]
        · have hb : (n - 2) / 2 + 1 < 2 ^ f := by omega
          simp only [h0, hodd, ↓reduceIte, get_node]
          by_cases hm0 : m = 0
          · subst hm0; simp; omega
          · simp only [hm0, ↓reduceIte]
            by_cases hmo : m % 2 = 1
            · simp only [hmo, ↓reduceIte]
              have : m ≠ n := by omega
              simp [this]
            · simp only [hmo, ↓reduceIte]
              rw [ih r ((n - 2) / 2) ((m - 2) / 2) x hb]
              by_cases hmn : m = n
              · subst hmn; simp
              · have : (m - 2) / 2 ≠ (n - 2) / 2 := by omega
                simp [this, hmn]
    have hs : ∀ (v : α) (l r : Trie α),
        (bif Nat.beq n 0 then Trie.node x l r
         else bif Nat.beq (n % 2) 1 then .node v (set d f l (n / 2) x) r
         else .node v l (set d f r ((n - 2) / 2) x)) =
        (if n = 0 then .node x l r
         else if n % 2 = 1 then .node v (set d f l (n / 2) x) r
         else .node v l (set d f r ((n - 2) / 2) x)) := by
      intro v l r
      by_cases h0 : n = 0
      · simp [h0]
      · by_cases h1 : n % 2 = 1 <;> simp [h0, h1, Nat.beq_eq_true_eq]
    cases t with
    | leaf =>
      apply key d .leaf .leaf
      · exact hs d .leaf .leaf
      · rw [get_leaf, get_node]
        by_cases hm : m = 0
        · simp [hm]
        · by_cases h1 : m % 2 = 1 <;> simp [hm, h1, get_leaf]
    | node v l r =>
      apply key v l r
      · exact hs v l r
      · rfl

end Trie

/-! ### Semantics -/

def litTrue (a : Nat → Bool) (l : Nat) : Bool := a (l / 2) == (l % 2 == 0)

def clauseTrue (a : Nat → Bool) (c : List Nat) : Prop := ∃ l ∈ c, litTrue a l = true

def Unsat (F : List (List Nat)) : Prop := ∀ a : Nat → Bool, ∃ c ∈ F, ¬ clauseTrue a c

/-! ### The checker -/

/-- 64 levels: every index below `2^64 - 1` fits. -/
abbrev fuel : Nat := 64

/-- partial assignment: 0 unassigned, 1 true, 2 false -/
def litVal (A : Trie Nat) (l : Nat) : Nat :=
  let v := A.get 0 (l / 2)
  if v == 1 then (if l % 2 == 0 then 1 else 2)
  else if v == 2 then (if l % 2 == 0 then 2 else 1) else 0

def assign (A : Trie Nat) (l : Nat) : Trie Nat :=
  Trie.set 0 fuel A (l / 2) (if l % 2 == 0 then 1 else 2)

inductive Res where | conflict | unit (l : Nat) | fail

def scan (A : Trie Nat) : List Nat → Option Nat → Res
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
    let w := litVal A l
    if w == 1 then .fail
    else if w == 2 then scan A ls acc
    else match acc with
      | none => scan A ls (some l)
      | some _ => .fail

/-- literals and indices stay below this, so every trie access fits in `fuel` levels -/
abbrev bnd : Nat := 2 ^ 62

def prop (F : Trie (List Nat)) (A : Trie Nat) : List Nat → Bool
  | [] => false
  | h :: hs =>
    let c := F.get [] h
    if c.isEmpty then false else
    match scan A c none with
    | .conflict => true
    | .unit u => if u < bnd then prop F (assign A u) hs else false
    | .fail => false

/-! ### Fast versions for the kernel (same values, proved below) -/

def litValF (A : Trie Nat) (l : Nat) : Nat :=
  let v := A.get 0 (l / 2)
  bif Nat.beq v 1 then (bif Nat.beq (l % 2) 0 then 1 else 2)
  else bif Nat.beq v 2 then (bif Nat.beq (l % 2) 0 then 2 else 1) else 0

def assignF (A : Trie Nat) (l : Nat) : Trie Nat :=
  Trie.set 0 fuel A (l / 2) (bif Nat.beq (l % 2) 0 then 1 else 2)

def scanF (A : Trie Nat) (c : List Nat) : Option Nat → Res :=
  List.rec (motive := fun _ => Option Nat → Res)
    (fun acc => match acc with | none => .conflict | some u => .unit u)
    (fun l _ ih acc =>
      let w := litValF A l
      bif Nat.beq w 1 then .fail
      else bif Nat.beq w 2 then ih acc
      else match acc with
        | none => ih (some l)
        | some _ => .fail) c

def propF (F : Trie (List Nat)) (A : Trie Nat) (hs : List Nat) : Bool :=
  List.rec (motive := fun _ => Trie Nat → Bool) (fun _ => false)
    (fun h _ ih A =>
      let c := F.get [] h
      bif c.isEmpty then false else
      match scanF A c none with
      | .conflict => true
      | .unit u => bif Nat.blt u bnd then ih (assignF A u) else false
      | .fail => false) hs A

theorem litValF_eq (A : Trie Nat) (l : Nat) : litValF A l = litVal A l := by
  unfold litValF litVal
  generalize A.get 0 (l / 2) = v
  by_cases h1 : v = 1
  · subst h1; by_cases hl : l % 2 = 0 <;> simp [hl]
  · by_cases h2 : v = 2
    · subst h2; by_cases hl : l % 2 = 0 <;> simp [hl]
    · simp [h1, h2]

theorem assignF_eq (A : Trie Nat) (l : Nat) : assignF A l = assign A l := by
  unfold assignF assign
  by_cases hl : l % 2 = 0 <;> simp [hl]

theorem scanF_eq (A : Trie Nat) : ∀ (c : List Nat) (acc : Option Nat), scanF A c acc = scan A c acc := by
  intro c
  induction c with
  | nil => intro acc; cases acc <;> rfl
  | cons l ls ih =>
    intro acc
    show (bif Nat.beq (litValF A l) 1 then Res.fail
      else bif Nat.beq (litValF A l) 2 then scanF A ls acc
      else match acc with | none => scanF A ls (some l) | some _ => .fail) = _
    simp only [scan, litValF_eq, ih]
    by_cases h1 : litVal A l = 1
    · simp [h1]
    · by_cases h2 : litVal A l = 2
      · simp [h2]
      · cases acc <;> simp [h1, h2, ih]

theorem propF_eq (F : Trie (List Nat)) : ∀ (hs : List Nat) (A : Trie Nat), propF F A hs = prop F A hs := by
  intro hs
  induction hs with
  | nil => intro A; rfl
  | cons h hs ih =>
    intro A
    show (bif (F.get [] h).isEmpty then false else
      match scanF A (F.get [] h) none with
      | .conflict => true
      | .unit u => bif Nat.blt u bnd then propF F (assignF A u) hs else false
      | .fail => false) = _
    simp only [prop, scanF_eq, assignF_eq, ih]
    by_cases he : (F.get [] h).isEmpty = true
    · simp [he]
    · simp only [he]
      cases scan A (F.get [] h) none with
      | conflict => rfl
      | unit u => by_cases hu : u < bnd <;> simp [hu]
      | fail => rfl

def neg (l : Nat) : Nat := if l % 2 == 0 then l + 1 else l - 1

def initA (c : List Nat) : Trie Nat := c.foldl (fun A l => assign A (neg l)) .leaf

def loadF : Nat → Trie (List Nat) → List (List Nat) → Trie (List Nat) × Nat
  | k, F, [] => (F, k)
  | k, F, c :: cs => loadF (k + 1) (Trie.set [] fuel F k c) cs

def run (F : Trie (List Nat)) (k : Nat) : List (List Nat) → List (List Nat) → Bool
  | [], _ => false
  | _, [] => false
  | c :: cs, hs :: hss =>
    if k < bnd && c.all (· < bnd) && propF F (initA c) hs then
      (if c.isEmpty then true else run (Trie.set [] fuel F k c) (k + 1) cs hss)
    else false

/-- `check F lemmas hints`: each lemma is RUP from the earlier clauses using its hints (indices into the
list `F ++ lemmas`), and the last lemma checked is the empty clause. -/
def check (F : List (List Nat)) (lemmas hints : List (List Nat)) : Bool :=
  F.length < bnd && F.all (fun c => !c.isEmpty) && run (loadF 0 .leaf F).1 F.length lemmas hints

/-! ### Soundness -/

theorem fuel_big : bnd + 2 < 2 ^ fuel := by decide

def Cons (a : Nat → Bool) (A : Trie Nat) : Prop :=
  ∀ v, (A.get 0 v = 1 → a v = true) ∧ (A.get 0 v = 2 → a v = false)

def Good (a : Nat → Bool) (F : Trie (List Nat)) : Prop :=
  ∀ n, F.get [] n ≠ [] → clauseTrue a (F.get [] n)

theorem litVal_one {a A l} (h : Cons a A) (hv : litVal A l = 1) : litTrue a l = true := by
  unfold litVal at hv; unfold litTrue
  have h1 := (h (l / 2)).1; have h2 := (h (l / 2)).2
  revert hv h1 h2
  generalize A.get 0 (l / 2) = w
  intro hv h1 h2
  by_cases w1 : w = 1
  · subst w1; have := h1 rfl; rw [this]; by_cases hl : l % 2 = 0 <;> simp_all
  · by_cases w2 : w = 2
    · subst w2; have := h2 rfl; rw [this]; by_cases hl : l % 2 = 0 <;> simp_all
    · simp [w1, w2] at hv

theorem litVal_two {a A l} (h : Cons a A) (hv : litVal A l = 2) : litTrue a l = false := by
  unfold litVal at hv; unfold litTrue
  have h1 := (h (l / 2)).1; have h2 := (h (l / 2)).2
  revert hv h1 h2
  generalize A.get 0 (l / 2) = w
  intro hv h1 h2
  by_cases w1 : w = 1
  · subst w1; have := h1 rfl; rw [this]; by_cases hl : l % 2 = 0 <;> simp_all
  · by_cases w2 : w = 2
    · subst w2; have := h2 rfl; rw [this]; by_cases hl : l % 2 = 0 <;> simp_all
    · simp [w1, w2] at hv

theorem scan_conflict {A} : ∀ (c : List Nat) (acc : Option Nat), scan A c acc = .conflict →
    acc = none ∧ ∀ l ∈ c, litVal A l = 2 := by
  intro c
  induction c with
  | nil => intro acc h; cases acc <;> simp [scan] at h ⊢
  | cons l ls ih =>
    intro acc h
    simp only [scan] at h
    by_cases w1 : litVal A l = 1
    · simp [w1] at h
    · by_cases w2 : litVal A l = 2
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

theorem scan_unit {A u} : ∀ (c : List Nat) (acc : Option Nat), scan A c acc = .unit u →
    ∀ l ∈ c, litVal A l = 2 ∨ l = u := by
  intro c
  induction c with
  | nil => intro acc h l hl; simp at hl
  | cons l ls ih =>
    intro acc h x hx
    simp only [scan] at h
    by_cases w1 : litVal A l = 1
    · simp [w1] at h
    · by_cases w2 : litVal A l = 2
      · simp [w2] at h
        cases hx with
        | head => exact Or.inl w2
        | tail _ hx => exact ih acc h x hx
      · simp [w1, w2] at h
        cases acc with
        | none =>
          have hu : ∀ acc', scan A ls acc' = .unit u → acc' = some l → u = l := by
            intro acc'
            clear ih hx h
            induction ls generalizing acc' with
            | nil => intro h1 h2; subst h2; simp [scan] at h1; exact h1.symm
            | cons m ms ihm =>
              intro h1 h2
              simp only [scan] at h1
              by_cases v1 : litVal A m = 1
              · simp [v1] at h1
              · by_cases v2 : litVal A m = 2
                · simp [v2] at h1; exact ihm acc' h1 h2
                · subst h2; simp [v1, v2] at h1
          cases hx with
          | head => exact Or.inr (hu _ h rfl).symm
          | tail _ hx => exact ih (some l) h x hx
        | some _ => simp at h

theorem neg_true (a : Nat → Bool) (l : Nat) : litTrue a (neg l) = !litTrue a l := by
  unfold neg litTrue
  by_cases hl : l % 2 = 0
  · have : (l + 1) / 2 = l / 2 := by omega
    have h2 : (l + 1) % 2 = 1 := by omega
    simp [hl, this, h2]
  · have : (l - 1) / 2 = l / 2 := by omega
    have h2 : (l - 1) % 2 = 0 := by omega
    have h3 : l % 2 = 1 := by omega
    simp [this, h2, h3]

theorem assign_cons {a A u} (h : Cons a A) (hu : litTrue a u = true) (hb : u < bnd) :
    Cons a (assign A u) := by
  intro v
  unfold assign
  have hv : u / 2 + 1 < 2 ^ fuel := by have := fuel_big; omega
  rw [Trie.get_set 0 fuel A (u / 2) v _ hv]
  by_cases hvu : v = u / 2
  · subst hvu
    unfold litTrue at hu
    by_cases hl : u % 2 = 0 <;> simp_all
  · simp [hvu]; exact h v

theorem prop_sound {a F} (hF : Good a F) : ∀ (hs : List Nat) (A : Trie Nat), Cons a A →
    prop F A hs = true → False := by
  intro hs
  induction hs with
  | nil => intro A _ h; simp [prop] at h
  | cons h hs ih =>
    intro A hA hp
    simp only [prop] at hp
    by_cases he : (F.get [] h).isEmpty = true
    · simp [he] at hp
    · simp only [he, Bool.false_eq_true, ↓reduceIte] at hp
      have hne : F.get [] h ≠ [] := by intro h'; rw [h'] at he; simp at he
      obtain ⟨l, hl, hlt⟩ := hF h hne
      generalize hsc : scan A (F.get [] h) none = r at hp
      cases r with
      | conflict =>
        have := (scan_conflict _ _ hsc).2 l hl
        rw [litVal_two hA this] at hlt; simp at hlt
      | unit u =>
        by_cases hb : u < bnd
        · simp only [hb, ↓reduceIte] at hp
          have hlu := scan_unit _ _ hsc l hl
          have hut : litTrue a u = true := by
            cases hlu with
            | inl h2 => rw [litVal_two hA h2] at hlt; simp at hlt
            | inr h2 => rw [← h2]; exact hlt
          exact ih _ (assign_cons hA hut hb) hp
        · simp [hb] at hp
      | fail => simp at hp

theorem initA_cons {a} : ∀ (c : List Nat) (A : Trie Nat), Cons a A → (∀ l ∈ c, litTrue a l = false) →
    (∀ l ∈ c, l < bnd) → Cons a (c.foldl (fun A l => assign A (neg l)) A) := by
  intro c
  induction c with
  | nil => intro A hA _ _; exact hA
  | cons l ls ih =>
    intro A hA hf hb
    simp only [List.foldl]
    apply ih
    · apply assign_cons hA
      · rw [neg_true, hf l (by simp)]; rfl
      · have := hb l (by simp)
        have hbv : bnd = 4611686018427387904 := by decide
        unfold neg
        by_cases hl : l % 2 = 0
        · simp only [hl, beq_self_eq_true, ↓reduceIte]; omega
        · have : (l % 2 == 0) = false := by simp [hl]
          simp only [this, Bool.false_eq_true, ↓reduceIte]; omega
    · intro x hx; exact hf x (by simp [hx])
    · intro x hx; exact hb x (by simp [hx])

theorem rup_sound {a F c hs} (hF : Good a F) (hb : ∀ l ∈ c, l < bnd)
    (hp : prop F (initA c) hs = true) : clauseTrue a c := by
  apply Classical.byContradiction
  intro hn
  have hf : ∀ l ∈ c, litTrue a l = false := by
    intro l hl
    cases h : litTrue a l
    · rfl
    · exact absurd ⟨l, hl, h⟩ hn
  have hc : Cons a (initA c) := by
    apply initA_cons c .leaf _ hf hb
    intro v; simp [Trie.get_leaf]
  exact prop_sound hF hs _ hc hp

theorem run_sound {a} : ∀ (lemmas hints : List (List Nat)) (F : Trie (List Nat)) (k : Nat),
    Good a F → run F k lemmas hints = true → False := by
  intro lemmas
  induction lemmas with
  | nil => intro hints F k _ h; simp [run] at h
  | cons c cs ih =>
    intro hints F k hF h
    cases hints with
    | nil => simp [run] at h
    | cons hs hss =>
      simp only [run] at h
      by_cases hg : (k < bnd && c.all (· < bnd) && propF F (initA c) hs) = true
      · simp only [hg, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hg
        obtain ⟨⟨hk, hb⟩, hp⟩ := hg
        rw [propF_eq] at hp
        have hct := rup_sound hF hb hp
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

theorem loadF_good {a} : ∀ (cs : List (List Nat)) (k : Nat) (F : Trie (List Nat)),
    Good a F → (∀ c ∈ cs, clauseTrue a c) → k + cs.length < bnd →
    Good a (loadF k F cs).1 := by
  intro cs
  induction cs with
  | nil => intro k F hF _ _; exact hF
  | cons c cs ih =>
    intro k F hF hc hlen
    simp only [loadF]
    apply ih
    · intro n hn
      have hlen' : k + 1 < bnd := by simp only [List.length_cons] at hlen; omega
      have hkb : k + 1 < 2 ^ fuel := by have := fuel_big; omega
      rw [Trie.get_set [] fuel F k n c hkb] at hn ⊢
      by_cases hnk : n = k
      · simp [hnk]; exact hc c (by simp)
      · simp [hnk] at hn ⊢; exact hF n hn
    · intro x hx; exact hc x (by simp [hx])
    · simp only [List.length_cons] at hlen; omega

theorem check_sound (F lemmas hints : List (List Nat)) (h : check F lemmas hints = true) : Unsat F := by
  intro a
  apply Classical.byContradiction
  intro hn
  have hall : ∀ c ∈ F, clauseTrue a c := by
    intro c hc
    apply Classical.byContradiction
    intro h'
    exact hn ⟨c, hc, h'⟩
  unfold check at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlen, _⟩, hrun⟩ := h
  have hG : Good a (loadF 0 .leaf F).1 := by
    apply loadF_good F 0 .leaf _ hall (by omega)
    intro n hn; simp [Trie.get_leaf] at hn
  exact run_sound lemmas hints _ _ hG hrun

end Q9.Rup
end
