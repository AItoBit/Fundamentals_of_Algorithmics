import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # §1.7.1, Proposition 1.7.7
Cauchy's mean value theorem controls all sufficiently late secants. This
gives both cases of l'Hôpital's rule for a finite derivative-ratio limit.
The assumptions on function values concern integers only.
-/

open Filter
open scoped Topology

namespace Fundamentals.Preliminaries.Limits

variable {f g f' g' : ℝ → ℝ} {a : ℝ}

/-- The hypotheses on real extensions are only needed on a tail. -/
structure DerivativeRatio (f g f' g' : ℝ → ℝ) (a : ℝ) : Prop where
  df : ∀ᶠ x in atTop, HasDerivAt f (f' x) x
  dg : ∀ᶠ x in atTop, HasDerivAt g (g' x) x
  regular : ∀ᶠ x in atTop, g' x ≠ 0
  limit : Tendsto (fun x => f' x / g' x) atTop (𝓝 a)

private theorem secants (h : DerivativeRatio f g f' g' a) {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, n < m → g m ≠ g n ∧
      |(f m - f n) - a * (g m - g n)| ≤ δ * |g m - g n| := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (h.df.and (h.dg.and (h.regular.and (Metric.tendsto_nhds.mp h.limit δ hd))))
  obtain ⟨N, hN⟩ := exists_nat_gt b
  refine ⟨N, fun n hn m hm => ?_⟩
  have hnm : (n : ℝ) < m := by exact_mod_cast hm
  have hnx : b ≤ (n : ℝ) := hN.le.trans (by exact_mod_cast hn)
  have hc : ContinuousOn g (Set.Icc (n : ℝ) m) :=
    fun x hx => (hb x (hnx.trans hx.1)).2.1.continuousAt.continuousWithinAt
  have hdg : ∀ x ∈ Set.Ioo (n : ℝ) m, HasDerivAt g (g' x) x :=
    fun x hx => (hb x (hnx.trans hx.1.le)).2.1
  constructor
  · intro he
    obtain ⟨x, hx, heq⟩ := exists_hasDerivAt_eq_slope g g' hnm hc hdg
    apply (hb x (hnx.trans hx.1.le)).2.2.1
    rw [heq, he, sub_self, zero_div]
  · obtain ⟨x, hx, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hnm
      (fun x hx => (hb x (hnx.trans hx.1)).1.continuousAt.continuousWithinAt)
      (fun x hx => (hb x (hnx.trans hx.1.le)).1) g g' hc hdg
    obtain ⟨hne, herr⟩ := (hb x (hnx.trans hx.1.le)).2.2
    rw [Real.dist_eq] at herr
    have e : f m - f n = (f' x / g' x) * (g m - g n) := by
      rw [div_mul_eq_mul_div, eq_div_iff hne, ← heq, mul_comm]
    rw [e, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right herr.le (abs_nonneg _)

private theorem ratio_distance {x y : ℝ} (hy : y ≠ 0) :
    dist (x / y) a = |x - a * y| / |y| := by
  rw [Real.dist_eq, div_sub' hy, abs_div, mul_comm y a]

/-- Proposition 1.7.7, the 0/0 case. -/
theorem hopital_zero (h : DerivativeRatio f g f' g' a)
    (hf : Tendsto (fun n : ℕ => f n) atTop (𝓝 0))
    (hg : Tendsto (fun n : ℕ => g n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => f n / g n) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := secants h (half_pos hε)
  have hne : ∀ᶠ n : ℕ in atTop, g n ≠ 0 := by
    by_cases hz : ∃ k : ℕ, N ≤ k ∧ g k = 0
    · obtain ⟨k, hk, he⟩ := hz
      filter_upwards [eventually_gt_atTop k] with n hn
      rw [← he]
      exact (hN k hk n hn).1
    · filter_upwards [eventually_ge_atTop N] with n hn
      exact fun he => hz ⟨n, hn, he⟩
  filter_upwards [eventually_ge_atTop N, hne] with n hn hn'
  have hg' := hg.sub (tendsto_const_nhds (x := g n))
  have hi := le_of_tendsto_of_tendsto
    (((hf.sub (tendsto_const_nhds (x := f n))).sub (hg'.const_mul a)).abs)
    (hg'.abs.const_mul (ε / 2))
    ((eventually_gt_atTop n).mono fun m hm => (hN n hn m hm).2)
  rw [zero_sub, zero_sub, mul_neg, neg_sub_neg, abs_sub_comm, abs_neg] at hi
  rw [ratio_distance hn']
  exact lt_of_le_of_lt ((div_le_iff₀ (abs_pos.mpr hn')).mpr hi) (half_lt_self hε)

/-- Proposition 1.7.7, the infinite case. It suffices that the magnitude of
the denominator grows without bound, regardless of the numerator's limit. -/
theorem hopital_infty (h : DerivativeRatio f g f' g' a)
    (hg : Tendsto (fun n : ℕ => |g n|) atTop atTop) :
    Tendsto (fun n : ℕ => f n / g n) atTop (𝓝 a) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := secants h (show 0 < ε / 4 by positivity)
  filter_upwards [eventually_gt_atTop N, hg.eventually (eventually_gt_atTop |g N|),
    hg.eventually (eventually_gt_atTop (|f N - a * g N| / (ε / 2)))] with n hn h₁ h₂
  have hp := (abs_nonneg _).trans_lt h₁
  rw [ratio_distance (abs_pos.mp hp), div_lt_iff₀ hp]
  have hi := (div_lt_iff₀ (half_pos hε)).mp h₂
  have he := (hN N le_rfl n hn).2
  calc
    _ = |((f n - f N) - a * (g n - g N)) + (f N - a * g N)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ ε / 4 * (|g n| + |g N|) + |f N - a * g N| := by
      exact add_le_add_right (he.trans
        (mul_le_mul_of_nonneg_left (abs_sub _ _) (by positivity))) _
    _ < _ := by nlinarith [mul_lt_mul_of_pos_left h₁ hε]

end Fundamentals.Preliminaries.Limits
