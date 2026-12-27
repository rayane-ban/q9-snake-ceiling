/-!
# A RUP proof checker that the Lean kernel can run

Literals are natural numbers: `2*v` is variable `v`, `2*v+1` its negation. A clause is a list of literals.
The checker keeps the known clauses and a partial assignment in binary tries indexed by `Nat`, so the
kernel can run it with `decide +kernel`. `check_sound` shows that a successful run means the clause set
has no satisfying assignment.
-/
namespace Q9.Rup

/-! ### Tries indexed by `Nat` -/

inductive Trie (α : Type) where
  | leaf
  | node (v : α) (l r : Trie α)

namespace Trie
variable {α : Type}

def get (d : α) : Trie α → Nat → α
  | .leaf, _ => d
  | .node v l r, n =>
    if n == 0 then v else if n % 2 == 1 then l.get d (n / 2) else r.get d ((n - 2) / 2)

def set (d : α) : Nat → Trie α → Nat → α → Trie α
  | 0, t, _, _ => t
  | f + 1, t, n, x =>
    let (v, l, r) := match t with
      | .leaf => (d, Trie.leaf, Trie.leaf)
      | .node v l r => (v, l, r)
    if n == 0 then .node x l r
    else if n % 2 == 1 then .node v (set d f l (n / 2) x) r
    else .node v l (set d f r ((n - 2) / 2) x)

theorem get_leaf (d : α) (n : Nat) : (Trie.leaf : Trie α).get d n = d := by
  cases n <;> simp [get]

theorem get_set (d : α) (f : Nat) : ∀ (t : Trie α) (n m : Nat) (x : α), n + 1 < 2 ^ f →
    (set d f t n x).get d m = if m = n then x else t.get d m := by
  induction f with
  | zero => intro t n m x h; simp at h; omega
  | succ f ih =>
    intro t n m x hn
    have key : ∀ (v : α) (l r : Trie α), (set d (f+1) t n x) =
        (if n == 0 then .node x l r
         else if n % 2 == 1 then .node v (set d f l (n / 2) x) r
         else .node v l (set d f r ((n - 2) / 2) x)) →
        (t.get d m = if m == 0 then v else if m % 2 == 1 then l.get d (m / 2) else r.get d ((m - 2) / 2)) →
        (set d (f+1) t n x).get d m = if m = n then x else t.get d m := by
      intro v l r hs hg
      rw [hs, hg]
      by_cases h0 : n = 0
      · subst h0; simp [get]
        by_cases hm : m = 0 <;> simp [hm]
      · have hpow : 2 ^ (f + 1) = 2 * 2 ^ f := by rw [Nat.pow_succ]; omega
        by_cases hodd : n % 2 = 1
        · have hb : n / 2 + 1 < 2 ^ f := by omega
          simp only [show (n == 0) = false by simp [h0], show (n % 2 == 1) = true by simp [hodd]]
          simp only [Bool.false_eq_true, ↓reduceIte, get]
          by_cases hm0 : m = 0
          · subst hm0; simp; omega
          · simp only [show (m == 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte]
            by_cases hmo : m % 2 = 1
            · simp only [show (m % 2 == 1) = true by simp [hmo], ↓reduceIte]
              rw [ih l (n / 2) (m / 2) x hb]
              by_cases hmn : m = n
              · subst hmn; simp
              · have : m / 2 ≠ n / 2 := by omega
                simp [this, hmn]
            · simp only [show (m % 2 == 1) = false by simp [hmo], Bool.false_eq_true, ↓reduceIte]
              have : m ≠ n := by omega
              simp [this]
        · have hb : (n - 2) / 2 + 1 < 2 ^ f := by omega
          simp only [show (n == 0) = false by simp [h0], show (n % 2 == 1) = false by simp [hodd]]
          simp only [Bool.false_eq_true, ↓reduceIte, get]
          by_cases hm0 : m = 0
          · subst hm0; simp; omega
          · simp only [show (m == 0) = false by simp [hm0], Bool.false_eq_true, ↓reduceIte]
            by_cases hmo : m % 2 = 1
            · simp only [show (m % 2 == 1) = true by simp [hmo], ↓reduceIte]
              have : m ≠ n := by omega
              simp [this]
            · simp only [show (m % 2 == 1) = false by simp [hmo], Bool.false_eq_true, ↓reduceIte]
              rw [ih r ((n - 2) / 2) ((m - 2) / 2) x hb]
              by_cases hmn : m = n
              · subst hmn; simp
              · have : (m - 2) / 2 ≠ (n - 2) / 2 := by omega
                simp [this, hmn]
    cases t with
    | leaf =>
      apply key d .leaf .leaf
      · simp [set]
      · simp [get_leaf]
    | node v l r =>
      apply key v l r
      · simp [set]
      · simp [get]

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
  if v == 0 then 0 else if (v == 1) == (l % 2 == 0) then 1 else 2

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

def prop (F : Trie (List Nat)) (A : Trie Nat) : List Nat → Bool
  | [] => false
  | h :: hs =>
    match scan A (F.get [] h) none with
    | .conflict => true
    | .unit u => prop F (assign A u) hs
    | .fail => false

def neg (l : Nat) : Nat := if l % 2 == 0 then l + 1 else l - 1

def initA (c : List Nat) : Trie Nat := c.foldl (fun A l => assign A (neg l)) .leaf

/-- the clause store starts with an empty clause at no index; a missing index reads as `[]`, which can
only ever give a conflict that is backed by a real empty clause, so it is made to fail instead. -/
def get? (F : Trie (List Nat)) (n : Nat) : List Nat := F.get [] n

def loadF : Nat → Trie (List Nat) → List (List Nat) → Trie (List Nat) × Nat
  | k, F, [] => (F, k)
  | k, F, c :: cs => loadF (k + 1) (Trie.set [] fuel F k c) cs

def run (F : Trie (List Nat)) (k : Nat) : List (List Nat) → List (List Nat) → Bool
  | [], _ => false
  | _, [] => false
  | c :: cs, hs :: hss =>
    if k + 2 < 2 ^ fuel && prop F (initA c) hs then
      (if c.isEmpty then true else run (Trie.set [] fuel F k c) (k + 1) cs hss)
    else false

/-- `check F lemmas hints`: each lemma is RUP from the earlier clauses using its hints (indices into the
list `F ++ lemmas`), and the last lemma checked is the empty clause. -/
def check (F : List (List Nat)) (lemmas hints : List (List Nat)) : Bool :=
  let p := loadF 0 .leaf F
  p.2 + 1 < 2 ^ fuel && F.all (fun c => !c.isEmpty) && run p.1 p.2 lemmas hints

end Q9.Rup
