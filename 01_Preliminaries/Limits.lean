import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! # §1.7.1 Limits of sequences
The limit laws are stated with filters, with the two threshold definitions
translated explicitly. Proposition 1.7.7 is in the separate calculus module.
-/

open Filter
open scoped Topology

namespace Fundamentals.Preliminaries.Limits

variable {f g : ℕ → ℝ} {a b : ℝ}

/-- Definition 1.7.1. -/
theorem finite_limit_iff :
    Tendsto f atTop (𝓝 a) ↔ ∀ ε > 0, ∃ N, ∀ n ≥ N, |f n - a| < ε := by
  simp only [Metric.tendsto_nhds, eventually_atTop, Real.dist_eq]

/-- Definition 1.7.2. -/
theorem positive_infinity_iff :
    Tendsto f atTop atTop ↔ ∀ A : ℝ, ∃ N, ∀ n ≥ N, A < f n := by
  constructor
  · exact fun h A => eventually_atTop.mp (h.eventually (eventually_gt_atTop A))
  · exact fun h => tendsto_atTop.mpr fun A =>
      (eventually_atTop.mpr (h A)).mono fun _ hn => hn.le

theorem negative_infinity_iff :
    Tendsto f atTop atBot ↔ ∀ A : ℝ, ∃ N, ∀ n ≥ N, f n < A := by
  constructor
  · exact fun h A => eventually_atTop.mp (h.eventually (eventually_lt_atBot A))
  · exact fun h => tendsto_atBot.mpr fun A =>
      (eventually_atTop.mpr (h A)).mono fun _ hn => hn.le

/-- Proposition 1.7.3. -/
theorem add (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => f n + g n) atTop (𝓝 (a+b)) := hf.add hg

/-- Proposition 1.7.4. -/
theorem mul (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) :
    Tendsto (fun n => f n * g n) atTop (𝓝 (a*b)) := hf.mul hg

/-- Proposition 1.7.5. -/
theorem div (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun n => f n / g n) atTop (𝓝 (a/b)) := hf.div hg hb

/-- Proposition 1.7.6, first case. Eventual nonvanishing ensures that the
ratios are defined in the usual sense even though Lean totalizes division. -/
theorem ratio_zero (hf : ∀ᶠ n in atTop, f n ≠ 0)
    (h : Tendsto (fun n => f (n+1) / f n) atTop (𝓝 a)) (ha : -1 < a ∧ a < 1) :
    Tendsto f atTop (𝓝 0) := by
  apply Summable.tendsto_atTop_zero
  apply summable_of_ratio_test_tendsto_lt_one (abs_lt.mpr ha) hf
  simpa only [Real.norm_eq_abs, abs_div] using h.abs

private theorem to_infty_of_inv (hf : ∀ᶠ n in atTop, 0 < f n)
    (h : Tendsto (fun n => (f n)⁻¹) atTop (𝓝 0)) : Tendsto f atTop atTop := by
  have h' : Tendsto (fun n => (f n)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h, hf.mono fun _ hn => inv_pos.mpr hn⟩
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h'

/-- Proposition 1.7.6, second case. -/
theorem ratio_infty (hf : ∀ᶠ n in atTop, 0 < f n)
    (h : Tendsto (fun n => f (n+1) / f n) atTop (𝓝 a)) (ha : 1 < a) :
    Tendsto f atTop atTop := by
  have ha' : 0 < a := by linarith
  apply to_infty_of_inv hf
  apply ratio_zero (a := a⁻¹) (hf.mono fun _ hn => inv_ne_zero hn.ne')
  · simpa only [inv_div, inv_div_inv] using h.inv₀ ha'.ne'
  · exact ⟨by linarith [inv_pos.mpr ha'], inv_lt_one_of_one_lt₀ ha⟩

/-- Proposition 1.7.8 and Problem 1.37. -/
theorem order (hf : Tendsto f atTop (𝓝 a)) (hg : Tendsto g atTop (𝓝 b))
    (h : ∀ᶠ n in atTop, f n ≤ g n) : a ≤ b := le_of_tendsto_of_tendsto hf hg h

private theorem even_indices : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
  tendsto_atTop_mono (fun n => by change n ≤ 2*n; omega) tendsto_id

private theorem odd_indices : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
  (tendsto_add_atTop_nat 1).comp even_indices

/-- Problem 1.34. An alternating sign and its negative. -/
theorem cancellation :
    ∃ f g : ℕ → ℝ, (∀ a, ¬ Tendsto f atTop (𝓝 a)) ∧ (∀ b, ¬ Tendsto g atTop (𝓝 b)) ∧
      Tendsto (fun n => f n + g n) atTop (𝓝 0) ∧
      Tendsto (fun n => f n / g n) atTop (𝓝 (-1)) := by
  have h : ∀ a : ℝ, ¬ Tendsto (fun n : ℕ => (-1 : ℝ)^n) atTop (𝓝 a) := by
    intro a ha
    have he : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 a) := by
      simpa [Function.comp_def] using ha.comp even_indices
    have ho : Tendsto (fun _ : ℕ => (-1 : ℝ)) atTop (𝓝 a) := by
      simpa [Function.comp_def, pow_succ] using ha.comp odd_indices
    have := tendsto_nhds_unique he tendsto_const_nhds
    have := tendsto_nhds_unique ho tendsto_const_nhds
    linarith
  refine ⟨fun n => (-1)^n, fun n => -((-1)^n), h, ?_, ?_, ?_⟩
  · intro b hb
    exact h (-b) (by simpa using hb.neg)
  · simp
  · apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [div_neg, div_self (pow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0))]

/-- Problem 1.35. Includes both endpoints x = ±1. -/
theorem exp_over_pow_zero {r : ℕ} (hr : 0 < r) {x : ℝ} (hx : |x| ≤ 1) :
    Tendsto (fun n : ℕ => x ^ n / (n : ℝ) ^ r) atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => ((n : ℝ) ^ r)⁻¹) atTop (𝓝 0) :=
    ((tendsto_pow_atTop hr.ne').comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq, sub_zero, abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ r)]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (pow_le_one₀ (abs_nonneg x) hx) (by positivity)) (by rwa [one_div])

/-- Problem 1.35. Exponential growth dominates every fixed power. -/
theorem exp_over_pow_infty (r : ℕ) {x : ℝ} (hx : 1 < x) :
    Tendsto (fun n : ℕ => x ^ n / (n : ℝ) ^ r) atTop atTop := by
  apply to_infty_of_inv
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have hx' : 0 < x := by linarith
    positivity
  · simpa only [inv_div] using tendsto_pow_const_div_const_pow_of_one_lt r hx

/-- Problem 1.35. Infinite oscillation, witnessed by opposite subsequence limits. -/
theorem exp_over_pow_oscillates (r : ℕ) {x : ℝ} (hx : x < -1) :
    let u := fun n : ℕ => x ^ n / (n : ℝ) ^ r
    Tendsto (fun n => u (2*n)) atTop atTop ∧
      Tendsto (fun n => u (2*n+1)) atTop atBot := by
  have h := exp_over_pow_infty r (show 1 < -x by linarith)
  constructor
  · exact (h.comp even_indices).congr' (by
      filter_upwards with n
      simp [pow_mul])
  · apply ((h.comp odd_indices).const_mul_atTop_of_neg (show (-1 : ℝ) < 0 by norm_num)).congr'
    filter_upwards with n
    simp [neg_div, pow_succ, pow_mul]

/-- Problem 1.36. The log estimate also handles arbitrary real exponents. -/
theorem iterated_log (a : ℝ) :
    Tendsto (fun n : ℕ => (Real.log (Real.log n)) ^ a / Real.log n) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop a (show (0 : ℝ) < 1 by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def, Real.rpow_one] using
    h.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))

end Fundamentals.Preliminaries.Limits
