import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Constructive majorants for running times (Problems 1.31–1.33) -/

namespace Fundamentals.InductiveCosts
open Finset
noncomputable section

/-- After division by n! each nonrecursive contribution is at most the
corresponding term in the exponential series at 2^k. This covers k = 1 too. -/
theorem factorial_bounds {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k : ℕ)
    (t : ℕ → ℝ) (base : t 1 = a)
    (step : ∀ n : ℕ, 1 ≤ n → t (n+1) = b * (↑(n+1) : ℝ)^k + ↑(n+1) * t n) :
    ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ ∀ n : ℕ, 1 ≤ n →
      u * n.factorial ≤ t n ∧ t n ≤ v * n.factorial := by
  let f : ℕ → ℝ := fun i => ((2:ℝ)^k)^i / i.factorial
  have pos (i) : 0 ≤ f i := by unfold f; positivity
  have s : Summable f := Real.summable_pow_div_factorial _
  refine ⟨a, a + b * ∑' i, f i, ha,
    add_pos_of_pos_of_nonneg ha (mul_nonneg hb.le (tsum_nonneg pos)), ?_⟩
  intro n hn
  have bounds : a ≤ t n / n.factorial ∧
      t n / n.factorial ≤ a + b * ∑ i ∈ range (n+1), f i := by
    induction n, hn using Nat.le_induction with
    | base =>
      simp only [base, Nat.factorial_one, Nat.cast_one, div_one]
      exact ⟨le_rfl, le_add_of_nonneg_right (mul_nonneg hb.le (sum_nonneg fun i _ => pos i))⟩
    | succ n hn ih =>
      have hF : (0:ℝ) < n.factorial := by positivity
      have eq : t (n+1) / (↑(n+1).factorial : ℝ) =
          t n / n.factorial + b * ((↑(n+1) : ℝ)^k / (↑(n+1).factorial : ℝ)) := by
        rw [step n hn, Nat.factorial_succ]
        push_cast
        field_simp
        ring
      rw [eq, sum_range_succ, mul_add, ← add_assoc]
      refine ⟨ih.1.trans (le_add_of_nonneg_right (by positivity)),
        add_le_add ih.2 (mul_le_mul_of_nonneg_left ?_ hb.le)⟩
      unfold f
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (n+1).lt_two_pow_self.le) _
  have hn' : (0:ℝ) < n.factorial := by positivity
  exact ⟨(le_div_iff₀ hn').mp bounds.1, (div_le_iff₀ hn').mp (bounds.2.trans
    (by gcongr; exact s.sum_le_tsum _ (fun i _ => pos i)))⟩

/-- Multiplication by n makes the prefix sums telescope. -/
def majorant (a d : ℝ) (n : ℕ) := (n+1:ℝ) * (a + 2*d*(harmonic n : ℝ))

theorem prefix_identity (a d : ℝ) (n : ℕ) :
    n * majorant a d n = 2 * ∑ k ∈ range n, majorant a d k + d * n * (n+3:ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    unfold majorant at *
    rw [harmonic_succ]
    push_cast
    have hu : ((n:ℝ)+1) * ((n:ℝ)+1)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination ih + (2*d*((n:ℝ)+2)) * hu

/-- The expected-cost inequality of Problem 1.33, with no sign constraint on t(0). -/
theorem expected_bound (t : ℕ → ℝ) {d : ℝ} (hd : 0 < d)
    (step : ∀ n : ℕ, 0 < n → t n ≤ d * n + 2 / (n:ℝ) * ∑ k ∈ range n, t k) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 3 ≤ n → t n ≤ c * n * Real.log n := by
  let a := |t 0| + 1
  have ha : 0 < a := by unfold a; positivity
  have aux (n : ℕ) : t n ≤ majorant a d n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · simp [hn, majorant, a]
        linarith [le_abs_self (t 0)]
      have hn' : (0:ℝ) < n := by positivity
      apply (step n (Nat.pos_of_ne_zero hn)).trans
      have hs : ∑ k ∈ range n, t k ≤ ∑ k ∈ range n, majorant a d k :=
        sum_le_sum fun k hk => ih k (mem_range.mp hk)
      apply le_of_mul_le_mul_left _ hn'
      rw [mul_add, ← mul_assoc (n:ℝ) (2 / (n:ℝ)), mul_div_cancel₀ _ hn'.ne',
        prefix_identity]
      nlinarith
  refine ⟨2*(a+4*d), by positivity, ?_⟩
  intro n hn
  have hn3 : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hl : 1 ≤ Real.log n :=
    (Real.le_log_iff_exp_le (by linarith)).mpr (by linarith [Real.exp_one_lt_d9])
  refine (aux n).trans ?_
  unfold majorant
  calc
    _ ≤ ((n:ℝ)+1) * ((a+4*d)*Real.log n) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [harmonic_le_one_add_log n, mul_le_mul_of_nonneg_left
        (harmonic_le_one_add_log n) hd.le]
    _ ≤ (2*(n:ℝ)) * ((a+4*d)*Real.log n) := by gcongr; linarith
    _ = _ := by ring

end
end Fundamentals.InductiveCosts
