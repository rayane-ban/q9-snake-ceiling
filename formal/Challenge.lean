module

public import Mathlib.InformationTheory.Hamming

public section

/-!
# Snakes and coils in the nine-dimensional cube

A snake of length `m` in the cube `Q₉` is a list of `m + 1` distinct vertices (Boolean vectors of length nine) in
which two vertices are adjacent, that is at Hamming distance one, exactly when they are consecutive. A coil of
length `m` is a list of `m ≥ 3` distinct vertices in which two vertices are adjacent exactly when they are
consecutive around the cycle. Lengths count edges.

`snake_9_upper`: every snake in `Q₉` has at most 238 edges.
`coil_9_upper`: every coil in `Q₉` has at most 240 edges.

These are the statements `UpperBound 9 238` and `CoilUpperBound 9 240` of Leaps in Bounds
(`LeapsInBounds/Statements/SnakeInTheBox.lean`), with its definitions `IsSnake`, `IsCoil` and `Adj` unfolded into
Mathlib's `hammingDist`, so they match those statements by `Iff.rfl`.
-/

/-- Every snake in the nine-dimensional cube has at most 238 edges. -/
theorem Q9Ceiling.snake_9_upper : ∀ m : ℕ, ∀ p : Fin (m + 1) → Fin 9 → Bool,
    (Function.Injective p ∧
      ∀ i j : Fin (m + 1), hammingDist (p i) (p j) = 1 ↔ (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) →
    m ≤ 238 := by
  sorry

/-- Every coil in the nine-dimensional cube has at most 240 edges. -/
theorem Q9Ceiling.coil_9_upper : ∀ m : ℕ, ∀ c : Fin m → Fin 9 → Bool,
    (3 ≤ m ∧ Function.Injective c ∧
      ∀ i j : Fin m, hammingDist (c i) (c j) = 1 ↔ ((i : ℕ) + 1) % m = j ∨ ((j : ℕ) + 1) % m = i) →
    m ≤ 240 := by
  sorry
