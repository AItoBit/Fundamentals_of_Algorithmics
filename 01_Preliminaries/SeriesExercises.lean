import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # §1.8, Problems 1.39 and 1.40
The p-series estimate compares each rectangle with an increment of a primitive.
The alternating series argument uses ordinary partial sums, so it does not
require absolute summability.
-/

open Filter Finset
open scoped Topology

namespace Fundamentals.Preliminaries.Series

private theorem rectangle {r x : ℝ} (hr : 1 < r) (hx : 0 < x) :
    (x + 1) ^ (-r) < (x + 1) ^ (1-r) / (1-r) - x ^ (1-r) / (1-r) := by
  let F (t : ℝ) := t ^ (1-r) / (1-r)
  have he : 1-r ≠ 0 := by linarith
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt F (t ^ (-r)) t := by
    intro t ht
    have h := (Real.hasDerivAt_rpow_const (p := 1-r) (Or.inl ht.ne')).div_const (1-r)
    rwa [show 1-r-1 = -r by ring, mul_div_cancel_left₀ _ he] at h
  obtain ⟨t, ht, heq⟩ := exists_hasDerivAt_eq_slope F (fun y => y ^ (-r))
    (show x < x+1 by linarith)
    (fun y hy => (hd y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => hd y (hx.trans hy.1))
  rw [add_sub_cancel_left, div_one] at heq
  exact heq ▸ Real.rpow_lt_rpow_of_neg (hx.trans ht.1) ht.2 (by linarith : -r < 0)

/-- Problem 1.39. Valid for every real exponent r > 1. Strictness of the
first rectangle is retained when passing to the limit. -/
theorem pseries_bound {r : ℝ} (hr : 1 < r) :
    ∃ L : ℝ, Tendsto (fun n : ℕ => ∑ i ∈ range n, ((i : ℝ) + 1) ^ (-r)) atTop (𝓝 L) ∧
      L < r / (r-1) := by
  let u := fun i : ℕ => ((i : ℝ) + 1) ^ (-r)
  let S := fun n => ∑ i ∈ range n, u i
  let B := fun n : ℕ => S n - (n : ℝ) ^ (1-r) / (1-r)
  have hs : Summable u := by
    simpa [u] using (summable_nat_add_iff (f := fun i : ℕ => (i : ℝ) ^ (-r)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  have hl : Tendsto S atTop (𝓝 (∑' i, u i)) := hs.hasSum.tendsto_sum_nat
  have step : ∀ n : ℕ, 1 ≤ n → B (n+1) < B n := by
    intro n hn
    have h := rectangle hr (show 0 < (n : ℝ) by exact_mod_cast hn)
    dsimp [B, S, u]
    rw [sum_range_succ, Nat.cast_succ]
    linarith
  refine ⟨_, hl, ?_⟩
  have hup : ∀ n : ℕ, 2 ≤ n → B n ≤ B 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih => exact (step k (by omega)).le.trans ih
  have hL : (∑' i, u i) ≤ B 2 := by
    apply le_of_tendsto hl
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine le_trans ?_ (hup n hn)
    exact le_sub_iff_add_le.mpr <| add_le_of_nonpos_right (div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  have hB : B 1 = r / (r-1) := by
    simp [B, S, u]
    have h : r-1 ≠ 0 := by linarith
    rw [← neg_sub r 1]
    field_simp
    ring
  exact (hL.trans_lt (step 1 le_rfl)).trans_eq hB

/-- Problem 1.40. Here f 0 is the first term. -/
theorem alternating_series {f : ℕ → ℝ} (hf : StrictAnti f)
    (hz : Tendsto f atTop (𝓝 0)) :
    let S := fun n => ∑ i ∈ range n, (-1 : ℝ)^i * f i
    ∃ L : ℝ, Tendsto S atTop (𝓝 L) ∧ f 0 - f 1 < L ∧ L < f 0 ∧
      ∀ n : ℕ, |L - S n| < f n := by
  intro S
  obtain ⟨L, hl⟩ := hf.antitone.tendsto_alternating_series_of_tendsto_zero hz
  have hstep : ∀ n, S (n+1) = S n + (-1 : ℝ)^n * f n := fun _ => sum_range_succ _ _
  have half : ∀ k : ℕ, S (2*k) < L ∧ L < S (2*k+1) := by
    intro k
    constructor
    · refine lt_of_lt_of_le ?_ (hf.antitone.alternating_series_le_tendsto hl (k+1))
      change S (2*k) < S (2*(k+1))
      rw [show 2*(k+1) = 2*k+1+1 by ring, hstep, hstep (2*k)]
      simp only [pow_succ, show (-1 : ℝ)^(2*k) = 1 by simp, one_mul, neg_one_mul]
      linarith [hf (Nat.lt_succ_self (2*k))]
    · refine lt_of_le_of_lt (hf.antitone.tendsto_le_alternating_series hl (k+1)) ?_
      change S (2*(k+1)+1) < S (2*k+1)
      rw [show 2*(k+1) = 2*k+1+1 by ring, hstep, hstep (2*k+1)]
      simp only [pow_succ, show (-1 : ℝ)^(2*k) = 1 by simp, one_mul, neg_one_mul, neg_neg]
      linarith [hf (Nat.lt_succ_self (2*k+1))]
  refine ⟨L, hl, ?_, ?_, ?_⟩
  · simpa [S, sum_range_succ, sub_eq_add_neg] using (half 1).1
  · simpa [S] using (half 0).2
  · intro n
    let k := n/2
    rcases (show n = 2*k ∨ n = 2*k+1 by dsimp [k]; omega) with he|he
    · rw [he, abs_of_pos (sub_pos.mpr (half k).1)]
      have h := (half k).2
      rw [hstep, show (-1 : ℝ)^(2*k) = 1 by simp, one_mul] at h
      linarith
    · rw [he, abs_of_neg (sub_neg.mpr (half k).2)]
      have h := (half (k+1)).1
      rw [show 2*(k+1) = 2*k+1+1 by ring, hstep, pow_succ,
        show (-1 : ℝ)^(2*k) = 1 by simp, one_mul, neg_one_mul] at h
      linarith

end Fundamentals.Preliminaries.Series
