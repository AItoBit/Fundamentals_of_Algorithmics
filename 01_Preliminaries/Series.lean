import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Bernoulli
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # §1.7.2 Simple series
The first term has index zero in sums over `range n`. A shift by one is
written explicitly for the power sums and the harmonic series.
-/

open Filter Finset
open scoped Topology

namespace Fundamentals.Preliminaries.Series

/-- Proposition 1.7.9. -/
theorem arithmetic_sum (a d : ℝ) (n : ℕ) :
    (∑ i ∈ range n, (a + i * d)) = a * n + n * ((n : ℝ) - 1) * d / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- The arithmetic series converges only in the all-zero case. -/
theorem arithmetic_summable_iff (a d : ℝ) :
    Summable (fun i : ℕ => a + i * d) ↔ a = 0 ∧ d = 0 := by
  constructor
  · intro h
    have hz := h.tendsto_atTop_zero
    have hd : d = 0 := by
      have h' := (hz.comp (tendsto_add_atTop_nat 1)).sub hz
      have hc : Tendsto (fun _ : ℕ => d) atTop (𝓝 0) := by
        rw [sub_zero] at h'
        apply h'.congr'
        filter_upwards with n
        simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
        ring
      exact tendsto_nhds_unique tendsto_const_nhds hc
    subst d
    simp only [mul_zero, add_zero] at hz
    exact ⟨tendsto_nhds_unique tendsto_const_nhds hz, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simpa only [zero_mul, mul_zero, add_zero] using (summable_zero : Summable (fun _ : ℕ => (0 : ℝ)))

/-- Proposition 1.7.10, including unit ratio. -/
theorem geometric_sum (a r : ℝ) (n : ℕ) :
    (∑ i ∈ range n, a * r ^ i) =
      if r = 1 then a * n else a * (1 - r ^ n) / (1 - r) := by
  rw [← mul_sum]
  split
  · subst r; simp
  · rename_i h
    rw [geom_sum_eq h n, ← neg_sub (r ^ n) 1, ← neg_sub r 1, mul_div_assoc, neg_div_neg_eq]

/-- Proposition 1.7.11. The zero first term is an exception to the converse. -/
theorem geometric_infinite_iff (a r : ℝ) :
    HasSum (fun i : ℕ => a * r ^ i) (a / (1 - r)) ↔ a = 0 ∨ (-1 < r ∧ r < 1) := by
  by_cases ha : a = 0
  · simp [ha]; exact hasSum_zero
  rw [or_iff_right ha, ← abs_lt, ← Real.norm_eq_abs]
  constructor
  · intro h
    exact summable_geometric_iff_norm_lt_one.mp ((summable_mul_left_iff ha).mp h.summable)
  · intro h
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_norm_lt_one h).mul_left a

/-- Proposition 1.7.12. -/
theorem weighted_geometric {r : ℝ} (hr : -1 < r ∧ r < 1) :
    HasSum (fun i : ℕ => (i : ℝ) * r ^ i) (r / (1 - r) ^ 2) :=
  hasSum_coe_mul_geometric_of_norm_lt_one (by rwa [Real.norm_eq_abs, abs_lt])

/-- Problem 1.44. The signs alternate through the powers of -x. -/
theorem alternating_weighted_geometric {x : ℝ} (hx : -1 < x ∧ x < 1) :
    HasSum (fun i : ℕ => ((i : ℝ) + 1) * (-x) ^ i) (1 / (1 + x) ^ 2) := by
  have h : -1 < -x ∧ -x < 1 := by constructor <;> linarith [hx.1, hx.2]
  have hsum := (weighted_geometric h).add
    ((geometric_infinite_iff 1 (-x)).mpr (Or.inr h))
  have hne : 1 + x ≠ 0 := by linarith [hx.1]
  convert hsum using 1
  · funext i; ring
  · rw [sub_neg_eq_add]; field_simp; ring

/-- Proposition 1.7.13. The rising factorial of length k+1. -/
theorem rising_sum (n k : ℕ) :
    (∑ i ∈ range n, ∏ j ∈ range (k + 1), ((i : ℝ) + 1 + j)) =
      (∏ j ∈ range (k + 2), ((n : ℝ) + j)) / (k + 2 : ℝ) := by
  induction n with
  | zero => simp [prod_range_succ']
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ,
      prod_range_succ' (fun j => (n : ℝ) + j) (k+1),
      prod_range_succ (fun j => (n : ℝ) + 1 + j) (k+1)]
    simp only [Nat.cast_zero, add_zero, Nat.cast_succ, show ∀ j : ℕ,
      (n : ℝ) + (j + 1) = n + 1 + j by intro; ring]
    field_simp
    ring

/-- Proposition 1.7.14. -/
theorem linear_sum (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ) + 1)) = n * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

/-- Proposition 1.7.15. -/
theorem square_sum (n : ℕ) :
    (∑ i ∈ range n, ((i : ℝ) + 1) ^ 2) =
      n * ((n : ℝ) + 1) * (2 * n + 1) / 6 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, Nat.cast_succ]; ring

open Polynomial in
/-- Proposition 1.7.16. Faulhaber's formula yields a rational remainder
polynomial of degree at most r, also valid for the constant powers. -/
theorem power_sum (r : ℕ) :
    ∃ p : ℚ[X], p.natDegree ≤ r ∧ ∀ n : ℕ,
      (∑ i ∈ Ico 1 (n + 1), (i : ℚ) ^ r) =
        (n : ℚ) ^ (r + 1) / (r + 1) + p.eval (n : ℚ) := by
  refine ⟨∑ i ∈ range r, C (bernoulli' (i+1) * (r+1).choose (i+1) / (r+1)) *
    X ^ (r-i), ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i _
    exact natDegree_mul_le.trans (by simp)
  · intro n
    rw [sum_Ico_pow, sum_range_succ', eval_finset_sum, add_comm]
    congr 1
    · simp
    · refine sum_congr rfl fun i _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X, Nat.add_sub_add_right]
      ring

/-- Sum of the first n reciprocals. -/
noncomputable def H (n : ℕ) : ℝ := ∑ i ∈ range n, 1 / ((i : ℝ) + 1)

theorem H_succ (n : ℕ) : H (n+1) = H n + 1 / ((n : ℝ) + 1) := sum_range_succ _ _

private theorem log_step {x : ℝ} (hx : 0 < x) :
    1 / (x + 1) ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x < 1 / x := by
  have hx' : 0 < x + 1 := by positivity
  constructor
  · have h := Real.log_le_sub_one_of_pos (div_pos hx hx')
    rw [Real.log_div hx.ne' hx'.ne', show x / (x+1) - 1 = -(1 / (x+1)) by
      field_simp; ring] at h
    linarith
  · have h := Real.log_lt_sub_one_of_pos (div_pos hx' hx)
      (by intro e; rw [div_eq_iff hx.ne'] at e; linarith)
    rw [Real.log_div hx'.ne' hx.ne', show (x+1)/x-1 = 1/x by field_simp; ring] at h
    exact h

/-- Proposition 1.7.17. Compare each increment with an increment of log. -/
theorem harmonic_bounds {n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) + 1) < H n ∧ H n ≤ 1 + Real.log n := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h := (log_step (show (0 : ℝ) < 1 by norm_num)).2
    simpa [H, Real.log_one, one_div] using h
  | succ n hn ih =>
    have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
    rw [H_succ, Nat.cast_succ]
    constructor
    · linarith [(log_step (show 0 < (n : ℝ) + 1 by positivity)).2, ih.1]
    · linarith [(log_step hn').1, ih.2]

/-- Problem 1.38. The preceding argument uses no integration. -/
theorem harmonic_diverges : Tendsto H atTop atTop := by
  apply tendsto_atTop_mono' _ _ (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [Function.comp_apply, Nat.cast_succ] using (harmonic_bounds hn).1.le

end Fundamentals.Preliminaries.Series
