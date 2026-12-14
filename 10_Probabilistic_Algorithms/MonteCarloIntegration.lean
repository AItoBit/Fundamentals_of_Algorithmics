import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # §10.5.2. Monte Carlo integration

The sample space is arbitrary. Each sample has the normalized Lebesgue
law on (a,b]. Pairwise independence is needed for the variance but not
for the mean. The confidence bound is nonasymptotic.
-/
noncomputable section
namespace Algorithmics.MonteCarloIntegration

open MeasureTheory ProbabilityTheory Finset

def uniform (a b : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((b-a)⁻¹) • volume.restrict (Set.Ioc a b)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {a b : ℝ} {f : ℝ → ℝ} {n : ℕ} {X : Fin n → Ω → ℝ}

def mcInt (a b : ℝ) (f : ℝ → ℝ) (X : Fin n → Ω → ℝ) (ω : Ω) :=
  ((b-a)/n) * ∑ i, f (X i ω)

theorem sample_L2 (hf : Continuous f)
    (hu : ∀ i, MeasurePreserving (X i) μ (uniform a b)) (i : Fin n) :
    MemLp (fun ω => f (X i ω)) 2 μ := by
  have h : MemLp f 2 (uniform a b) := by
    apply (memLp_two_iff_integrable_sq hf.measurable.aestronglyMeasurable).mpr
    have h' : IntegrableOn (fun x => f x ^ 2) (Set.Ioc a b) volume :=
      (hf.pow 2).integrableOn_Ioc
    exact h'.smul_measure ENNReal.ofReal_ne_top
  exact h.comp_measurePreserving (hu i)

theorem mean_height (hab : a < b) (hf : Continuous f)
    (hu : ∀ i, MeasurePreserving (X i) μ (uniform a b)) (i : Fin n) :
    (∫ ω, f (X i ω) ∂μ) = (b-a)⁻¹ * ∫ x in a..b, f x := by
  rw [← integral_map (hu i).aemeasurable hf.measurable.aestronglyMeasurable,
    (hu i).map_eq, uniform, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (sub_nonneg.mpr hab.le)),
    smul_eq_mul, intervalIntegral.integral_of_le hab.le]

theorem unbiased [IsProbabilityMeasure μ] (hn : 0 < n) (hab : a < b) (hf : Continuous f)
    (hu : ∀ i, MeasurePreserving (X i) μ (uniform a b)) :
    (∫ ω, mcInt a b f X ω ∂μ) = ∫ x in a..b, f x := by
  have hn' := Nat.cast_ne_zero (R := ℝ) |>.mpr hn.ne'
  have hw : b-a ≠ 0 := (sub_pos.mpr hab).ne'
  unfold mcInt
  rw [integral_const_mul, integral_finset_sum _ (f := fun i ω => f (X i ω))
    (fun i _ => (sample_L2 hf hu i).integrable (by norm_num))]
  simp_rw [mean_height hab hf hu]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem variance_formula (hn : 0 < n) (hf : Continuous f)
    (hu : ∀ i, MeasurePreserving (X i) μ (uniform a b))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ) :
    variance (mcInt a b f X) μ = (b-a)^2 * variance f (uniform a b) / n := by
  let Y := fun (i : Fin n) (ω : Ω) => f (X i ω)
  have he (i : Fin n) : variance (Y i) μ = variance f (uniform a b) :=
    (hu i).variance_fun_comp hf.measurable.aemeasurable
  have hi : (↑(univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (fun i j => IndepFun (Y i) (Y j) μ) :=
    fun _ _ _ _ hij => (hind hij).comp hf.measurable hf.measurable
  have hs : mcInt a b f X = fun ω => ((b-a)/n) * (∑ i, Y i) ω := by
    funext ω; simp [mcInt, Y, sum_apply]
  have hn' := Nat.cast_ne_zero (R := ℝ) |>.mpr hn.ne'
  rw [hs, variance_mul, IndepFun.variance_sum (X := Y) (fun i _ => sample_L2 hf hu i) hi]
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Chebyshev gives a rigorous confidence bound with no Gaussian approximation. -/
theorem error_bound [IsProbabilityMeasure μ] (hn : 0 < n) (hab : a < b) (hf : Continuous f)
    (hu : ∀ i, MeasurePreserving (X i) μ (uniform a b))
    (hind : Pairwise fun i j => IndepFun (X i) (X j) μ) {δ : ℝ} (hd : 0 < δ) :
    μ {ω | δ ≤ |mcInt a b f X ω - ∫ x in a..b, f x|} ≤
      ENNReal.ofReal (((b-a)^2 * variance f (uniform a b) / n) / δ^2) := by
  have h : MemLp (mcInt a b f X) 2 μ :=
    (memLp_finset_sum univ (f := fun i ω => f (X i ω))
      (fun i _ => sample_L2 hf hu i)).const_mul _
  have bound := meas_ge_le_variance_div_sq h hd
  rw [unbiased hn hab hf hu, variance_formula hn hf hu hind] at bound
  exact bound

end Algorithmics.MonteCarloIntegration
