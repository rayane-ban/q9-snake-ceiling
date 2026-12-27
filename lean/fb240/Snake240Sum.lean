module

public import Snake240Arithmetic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

public section
namespace Snake240
open Finset

/-- Antisymmetric weights cancel on every finite symmetric adjacency relation.
    This is independent of the geometry and uses ordered adjacent pairs. -/
theorem sum_edge_cancel {α : Type*} (T : Finset α) (adj : α → α → Prop)
    [DecidableRel adj] (d : α → Nat) (hsym : ∀ x y, adj x y ↔ adj y x) :
    (∑ x ∈ T, ∑ y ∈ T, if adj x y then edge (d x) (d y) else 0) = 0 := by
  let w : α → α → Int := fun x y => if adj x y then edge (d x) (d y) else 0
  have hswap : (∑ x ∈ T, ∑ y ∈ T, w x y) =
      ∑ x ∈ T, ∑ y ∈ T, w y x := Finset.sum_comm
  have hzero : (∑ x ∈ T, ∑ y ∈ T, (w x y + w y x)) = 0 := by
    calc
      _ = ∑ x ∈ T, ∑ y ∈ T, (0 : Int) := by
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : adj x y
        · have h' := (hsym x y).mp h
          simpa [w, h, h'] using edge_antisymmetric (d x) (d y)
        · have h' : ¬ adj y x := fun h' => h ((hsym x y).mpr h')
          simp [w, h, h']
      _ = _ := by simp
  simp only [Finset.sum_add_distrib] at hzero
  change (∑ x ∈ T, ∑ y ∈ T, w x y) = 0
  omega

#print axioms sum_edge_cancel
end Snake240
