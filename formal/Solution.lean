module

public import Q9.Final

public section

/-!
# Proofs of the Challenge statements

The proofs are `Q9.Final.upperBound_9_238` and `Q9.Final.coilUpperBound_9_240`; their types are the Leaps in
Bounds statements, which unfold to the Challenge statements.
-/

theorem Q9Ceiling.snake_9_upper : ∀ m : ℕ, ∀ p : Fin (m + 1) → Fin 9 → Bool,
    (Function.Injective p ∧
      ∀ i j : Fin (m + 1), hammingDist (p i) (p j) = 1 ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
    m ≤ 238 :=
  Q9.Final.upperBound_9_238

theorem Q9Ceiling.coil_9_upper : ∀ m : ℕ, ∀ c : Fin m → Fin 9 → Bool,
    (3 ≤ m ∧ Function.Injective c ∧
      ∀ i j : Fin m, hammingDist (c i) (c j) = 1 ↔ ((i : ℕ) + 1) % m = j ∨ ((j : ℕ) + 1) % m = i) →
    m ≤ 240 :=
  Q9.Final.coilUpperBound_9_240

/-- The statements match the registry's by `Iff.rfl`. -/
example : LeapsInBounds.SnakeInTheBox.UpperBound 9 238 ↔ (∀ m : ℕ, ∀ p : Fin (m + 1) → Fin 9 → Bool,
    (Function.Injective p ∧
      ∀ i j : Fin (m + 1), hammingDist (p i) (p j) = 1 ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
    m ≤ 238) := Iff.rfl

example : LeapsInBounds.SnakeInTheBox.CoilUpperBound 9 240 ↔ (∀ m : ℕ, ∀ c : Fin m → Fin 9 → Bool,
    (3 ≤ m ∧ Function.Injective c ∧
      ∀ i j : Fin m, hammingDist (c i) (c j) = 1 ↔ ((i : ℕ) + 1) % m = j ∨ ((j : ℕ) + 1) % m = i) →
    m ≤ 240) := Iff.rfl

#print axioms Q9Ceiling.snake_9_upper
#print axioms Q9Ceiling.coil_9_upper
