import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # §4.7.1. From the table to all sizes

We use the shifted sequence T(n)+2n to guess the closed form, then pass from
powers of two to arbitrary positive inputs without replacing floor by division. -/
namespace Fundamentals.Guesswork

def cost (n : ℕ) : ℕ :=
  if h : n < 2 then 1 else 3 * cost (n/2) + n
termination_by n
decreasing_by omega

theorem table : [1,2,4,8,16,32].map cost = [1,5,19,65,211,665] := by
  simp [cost]

theorem exact_powers (k : ℕ) : cost (2^k) + 2^(k+1) = 3^(k+1) := by
  induction k with
  | zero => simp [cost]
  | succ k ih =>
    have hp : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
    rw [cost, dif_neg (by rw [pow_succ]; omega), pow_succ 2 k, Nat.mul_div_cancel _ (by decide),
      pow_succ 2 (k+1), pow_succ 2 k, pow_succ 3 (k+1)]
    rw [pow_succ 2 k] at ih
    omega

theorem monotone_cost : Monotone cost := by
  intro a b hab
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases small : b < 2
    · rw [cost, dif_pos (by omega), cost, dif_pos small]
    rw [cost.eq_def b, dif_neg small]
    by_cases tiny : a < 2
    · rw [cost.eq_def a, dif_pos tiny]; omega
    rw [cost.eq_def a, dif_neg tiny]
    have := ih (b/2) (by omega) (show a/2 ≤ b/2 by omega)
    omega

theorem sandwich {n : ℕ} (hn : 0 < n) :
    3 ^ Nat.log 2 n ≤ cost n ∧ cost n ≤ 9 * 3 ^ Nat.log 2 n := by
  let k := Nat.log 2 n
  have h₁ := monotone_cost (Nat.pow_log_le_self 2 hn.ne')
  have h₂ := monotone_cost (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have h₃ := exact_powers k
  have h₄ := exact_powers (k+1)
  have h₅ : 2^k ≤ (3:ℕ)^k := Nat.pow_le_pow_left (by decide) k
  rw [pow_succ 2, pow_succ 3] at h₃
  rw [pow_succ 3, pow_succ 3] at h₄
  change 3^k ≤ cost n ∧ cost n ≤ 9*3^k
  change cost (2^k) ≤ cost n at h₁
  change cost n ≤ cost (2^(k+1)) at h₂
  omega

open Real

theorem power_identity (k : ℕ) :
    ((2:ℝ)^k) ^ logb 2 3 = 3^k := by
  rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm,
    Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]

/-- Concrete constants for the unconditional Θ(n^(lg 3)) conclusion. -/
theorem all_sizes {n : ℕ} (hn : 0 < n) :
    (n:ℝ) ^ logb 2 3 ≤ 3 * cost n ∧ (cost n:ℝ) ≤ 9 * (n:ℝ) ^ logb 2 3 := by
  let k := Nat.log 2 n
  have hx : 0 ≤ logb 2 3 := Real.logb_nonneg (by norm_num) (by norm_num)
  have lb : (2:ℝ)^k ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn.ne'
  have ub : (n:ℝ) ≤ 2^(k+1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have low := Real.rpow_le_rpow (by positivity) lb hx
  have high := Real.rpow_le_rpow (by positivity) ub hx
  rw [power_identity] at low
  rw [power_identity, pow_succ] at high
  have p : (3:ℝ)^k ≤ cost n := by exact_mod_cast (sandwich hn).1
  have q : (cost n:ℝ) ≤ 9 * 3^k := by exact_mod_cast (sandwich hn).2
  constructor <;> linarith

end Fundamentals.Guesswork
