import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.GoldenRatio
import Mathlib.Tactic.Ring

/-! # §§4.7.2–4.7.4 Worked recurrences
The formulas are proved from the original recurrence and its initial data.
For dyadic inputs the index i denotes log₂ n. This avoids any rounding.
-/

namespace Algorithmics.RecurrenceExamples

/-- Example 4.7.1, Binet's formula. -/
theorem fibonacci (n : ℕ) :
    (Nat.fib n : ℝ) = (((1 + Real.sqrt 5)/2)^n - ((1 - Real.sqrt 5)/2)^n) / Real.sqrt 5 :=
  Real.coe_fib_eq n

variable {t : ℕ → ℝ}

/-- Example 4.7.2, two distinct integer roots. -/
theorem distinct (h₀ : t 0 = 0) (h₁ : t 1 = 5)
    (h : ∀ n, t (n+2) = 3*t (n+1) + 4*t n) (n : ℕ) :
    t n = 4^n - (-1)^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [h₀]
  | one => norm_num [h₁]
  | more n h₀ h₁ => rw [h, h₁, h₀]; simp only [pow_succ]; ring

/-- Example 4.7.3, the double root 2 contributes n·2ⁿ. -/
theorem repeated (h₀ : t 0 = 0) (h₁ : t 1 = 1) (h₂ : t 2 = 2)
    (h : ∀ n, t (n+3) = 5*t (n+2) - 8*t (n+1) + 4*t n) (n : ℕ) :
    t n = (2 - (n : ℝ)/2)*2^n - 2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => norm_num [h₀]
    | 1 => norm_num [h₁]
    | 2 => norm_num [h₂]
    | n+3 =>
      rw [h, ih (n+2) (by omega), ih (n+1) (by omega), ih n (by omega)]
      simp only [pow_succ, Nat.cast_succ]; ring

/-- Example 4.7.4. -/
theorem geometric_forcing (h : ∀ n, t (n+1) = 2*t n + 3^(n+1)) (n : ℕ) :
    t n = (t 0 - 3)*2^n + 3^(n+1) := by
  induction n with
  | zero => ring
  | succ n ih => rw [h, ih]; simp only [pow_succ]; ring

/-- Example 4.7.5. -/
theorem affine_geometric (h : ∀ n, t (n+1) = 2*t n + ((n : ℝ)+6)*3^(n+1)) (n : ℕ) :
    t n = (t 0 - 9)*2^n + (n+3 : ℝ)*3^(n+1) := by
  induction n with
  | zero => ring
  | succ n ih => rw [h, ih]; simp only [Nat.cast_succ, pow_succ]; ring

/-- Example 4.7.6, Towers of Hanoi. -/
theorem hanoi (h₀ : t 0 = 0) (h : ∀ n, t (n+1) = 2*t n + 1) (n : ℕ) :
    t n = 2^n - 1 := by
  induction n with
  | zero => simp [h₀]
  | succ n ih => rw [h, ih, pow_succ]; ring

/-- Example 4.7.7. -/
theorem linear_forcing (h : ∀ n, t (n+1) = 2*t n + (n+1 : ℝ)) (n : ℕ) :
    t n = (t 0 + 2)*2^n - n - 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [h, ih, pow_succ, Nat.cast_succ]; ring

/-- Example 4.7.8, the coefficient of 4ⁿ vanishes precisely when t₀ = 1. -/
theorem cancellation (h : ∀ n, t (n+1) = 4*t n - 2^(n+1)) (n : ℕ) :
    t n = (t 0 - 1)*4^n + 2^n := by
  induction n with
  | zero => ring
  | succ n ih => rw [h, ih]; simp only [pow_succ]; ring

/-- Example 4.7.9. -/
theorem mixed (h₀ : t 0 = 0) (h : ∀ n, t (n+1) = 2*t n + (n+1 : ℝ) + 2^(n+1)) (n : ℕ) :
    t n = (n+2 : ℝ)*2^n - n - 2 := by
  induction n with
  | zero => simp [h₀]
  | succ n ih => rw [h, ih]; simp only [pow_succ, Nat.cast_succ]; ring

/-- Example 4.7.10. -/
theorem dyadic_linear (h₀ : t 1 = 1) (h : ∀ i : ℕ, t (2^(i+1)) = 3*t (2^i) + 2^(i+1))
    (i : ℕ) : t (2^i) = 3*3^i - 2*2^i := by
  induction i with
  | zero => norm_num [h₀]
  | succ i ih => rw [h, ih]; simp only [pow_succ]; ring

/-- Example 4.7.11. -/
theorem dyadic_square (h : ∀ i : ℕ, t (2^(i+1)) = 4*t (2^i) + (2^(i+1))^2)
    (i : ℕ) : t (2^i) = (t 1 + i)*4^i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [h, ih, ← pow_mul, mul_comm (i+1) 2, pow_mul, show (2 : ℝ)^2 = 4 by norm_num]
    simp only [Nat.cast_succ, pow_succ]; ring

/-- Example 4.7.12. -/
theorem dyadic_log (h : ∀ i : ℕ, t (2^(i+1)) = 2*t (2^i) + 2^(i+1)*(i+1 : ℝ))
    (i : ℕ) : t (2^i) = (t 1 + (i : ℝ)*(i+1)/2)*2^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [h, ih]; simp only [Nat.cast_succ, pow_succ]; ring

/-- Example 4.7.14. Shift by two to absorb both rounded subproblem sizes.
Only even inputs are needed in the subsequent doubling argument. -/
theorem shifted {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n)
    (hm : ∀ i j, n ≤ i → i ≤ j → t i ≤ t j)
    (h : ∀ m ≥ 2*n+2, t m ≤ t (m/2) + t ((m+1)/2) + t (1+(m+1)/2) + c*m) :
    t (2*n+2) ≤ 3*t (n+2) + 2*c*(2*n) := by
  have hb := h (2*n+2) le_rfl
  rw [show (2*n+2)/2 = n+1 by omega, show (2*n+2+1)/2 = n+1 by omega,
    show 1+(n+1) = n+2 by omega] at hb
  push_cast at hb
  have he : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [hm (n+1) (n+2) (by omega) (by omega)]

end Algorithmics.RecurrenceExamples
