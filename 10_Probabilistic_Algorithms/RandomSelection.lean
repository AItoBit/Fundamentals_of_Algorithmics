import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # §10.7.2. Randomized selection

Ranks start at zero. With distinct keys the pivot rank r is uniform
on [0,n). A partition costs n scan units. When r < i, keep the n-r-1
larger elements and change the rank to i-r-1. When r > i, keep the
r smaller elements with the original rank. A match ends the search.
-/
noncomputable section
namespace Algorithmics.RandomSelection

open Finset

/-- Add one partition and average the recursive work over all n pivots.
The matching pivot contributes zero to the numerator. -/
def roundCost (T : ℕ → ℕ → ℝ) (n i : ℕ) : ℝ :=
  n + ((∑ r ∈ range i, T (n-(r+1)) (i-(r+1))) +
    ∑ r ∈ Ico (i+1) n, T r i) / n

def capped : ℕ → ℕ → ℕ → ℝ
  | 0 => fun _ _ => 0
  | k+1 => roundCost (capped k)

/-- The input length is always enough fuel. -/
theorem stable {n i k : ℕ} (hi : i < n) (hk : n ≤ k) :
    capped k n i = capped n n i := by
  induction n using Nat.strong_induction_on generalizing k i with
  | h n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases k with
      | zero => omega
      | succ k =>
        rw [capped, capped, roundCost, roundCost]
        congr 3
        · apply sum_congr rfl
          intro r hr
          have hr' := mem_range.mp hr
          exact (ih _ (by omega) (by omega) (by omega)).trans
            (ih _ (by omega) (by omega) (by omega)).symm
        · apply sum_congr rfl
          intro r hr
          have hr' := mem_Ico.mp hr
          exact (ih _ (by omega) (by omega) (by omega)).trans
            (ih _ (by omega) (by omega) (by omega)).symm

def expected (n i : ℕ) := capped n n i

theorem recurrence {n i : ℕ} (hi : i < n) : expected n i = roundCost expected n i := by
  unfold expected
  rw [← stable hi (Nat.le_succ n), capped, roundCost, roundCost]
  congr 3
  · apply sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    exact stable (by omega) (by omega)
  · apply sum_congr rfl
    intro r hr
    have hr' := mem_Ico.mp hr
    exact stable (by omega) (by omega)

private theorem triangle (n : ℕ) :
    (∑ r ∈ range n, (r : ℝ)) = n*((n : ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- The expected remaining length is at most 3n/4, uniformly in i. -/
theorem shrink {n i : ℕ} (hi : i < n) :
    (∑ r ∈ range i, ((n-(r+1) : ℕ) : ℝ)) +
      (∑ r ∈ Ico (i+1) n, (r : ℝ)) ≤ 3*(n : ℝ)^2/4 := by
  have split : (∑ r ∈ range i, ((n-(r+1) : ℕ) : ℝ)) =
      ∑ r ∈ range i, ((n : ℝ)-1-r) := by
    refine sum_congr rfl fun r hr => ?_
    have hr' := mem_range.mp hr
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [split, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_Ico_eq_sub _ hi, triangle, triangle, triangle, Nat.cast_succ]
  nlinarith [sq_nonneg ((n : ℝ)-2*i), Nat.cast_nonneg (α := ℝ) n,
    Nat.cast_nonneg (α := ℝ) i]

/-- At most 4n expected scan units for every target rank. -/
theorem linear {n i : ℕ} (hi : i < n) : expected n i ≤ 4*n := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    rw [recurrence hi, roundCost]
    have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    rw [← le_sub_iff_add_le', div_le_iff₀ hn]
    calc
      _ ≤ (∑ r ∈ range i, 4*((n-(r+1) : ℕ) : ℝ)) +
          (∑ r ∈ Ico (i+1) n, 4*(r : ℝ)) := by
        apply add_le_add
        · apply sum_le_sum
          intro r hr
          have hr' := mem_range.mp hr
          exact ih _ (by omega) (by omega)
        · apply sum_le_sum
          intro r hr
          have hr' := mem_Ico.mp hr
          exact ih _ (by omega) (by omega)
      _ ≤ _ := by
        rw [← mul_sum, ← mul_sum, ← mul_add]
        linarith [shrink hi]

end Algorithmics.RandomSelection
