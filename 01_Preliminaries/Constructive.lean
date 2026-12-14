import Mathlib.Data.Real.GoldenRatio
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Constructive induction (§1.6.4 and Problems 1.27–1.30)

The exponential estimates use only the two-step recurrence. The separate
closed-form result is an application of Mathlib's proof of Binet's formula. -/

namespace Fundamentals.Constructive
open Nat Finset
open scoped goldenRatio

theorem deMoivre (n : ℕ) :
    (fib n : ℝ) = (φ ^ n - (-φ⁻¹) ^ n) / Real.sqrt 5 := by
  rw [Real.inv_goldenRatio, neg_neg, Real.coe_fib_eq]

/-- Two consecutive lower bounds propagate whenever the base satisfies
the quadratic inequality from the induction step. -/
theorem propagate {x : ℝ} (hx : 0 ≤ x) (h : x^2 ≤ 1 + x) (m : ℕ)
    (a : x^m < fib m) (b : x^(m+1) < fib (m+1)) :
    ∀ n ≥ m, x^n < fib n := by
  suffices ∀ k, x^(m+k) < fib (m+k) ∧ x^(m+k+1) < fib (m+k+1) by
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
    exact (this k).1
  intro k
  induction k with
  | zero => exact ⟨a, b⟩
  | succ k ih =>
    refine ⟨ih.2, ?_⟩
    rw [← Nat.add_assoc, Nat.add_assoc, show 1+1 = (2:ℕ) from rfl, fib_add_two,
      Nat.cast_add, pow_add]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (pow_nonneg hx _)) ?_
    rw [mul_add, mul_one, ← pow_succ]
    exact add_lt_add ih.1 ih.2

theorem sharp_threshold (m : ℕ) :
    (∀ n ≥ m, (3/2 : ℝ)^n < fib n) ↔ 11 ≤ m := by
  have f10 : fib 10 = 55 := by decide
  have f11 : fib 11 = 89 := by decide
  have f12 : fib 12 = 144 := by decide
  constructor
  · intro h
    by_contra! hlt
    have := h 10 (by omega)
    norm_num [f10] at this
  · intro hm n hn
    exact propagate (x := (3/2:ℝ)) (by norm_num) (by norm_num) 11
      (by norm_num [f11]) (by norm_num [f12]) n (hm.trans hn)

theorem upper_power {y : ℝ} (hy : 1 < y) (step : 1+y ≤ y^2) (n : ℕ) :
    (fib n : ℝ) < y^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simpa
  | more n h₀ h₁ =>
    rw [fib_add_two, Nat.cast_add, pow_add]
    refine lt_of_lt_of_le (add_lt_add h₀ h₁) ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left step (show 0 ≤ y^n by positivity)]

/-- Count additions in the naive call tree, excluding the two base cases. -/
def additions : ℕ → ℕ
  | 0 | 1 => 0
  | n+2 => additions n + additions (n+1) + 1

theorem exact_additions (n : ℕ) : additions n + 1 = fib (n+1) := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n a b =>
    rw [additions, fib_add_two (n := n+1)]
    omega

theorem additions_bounds {n : ℕ} (hn : 2 ≤ n) :
    fib n ≤ additions n ∧ additions n + 1 ≤ 2 * fib n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 k]
  have h := exact_additions (k+2)
  rw [fib_add_two (n := k+1)] at h
  change additions (k+2) + 1 = fib (k+1) + fib (k+2) at h
  have hp : 0 < fib (k+1) := fib_pos.mpr (Nat.succ_pos k)
  have hh : fib (k+1) ≤ fib (k+2) := fib_le_fib_succ
  omega

theorem binomial_shift (n k : ℕ) :
    ∑ i ∈ range (k+1), k.choose i * fib (n+i) = fib (n+2*k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    have h := sum_choose_succ_mul (fun i _ => fib (n+i)) k
    simp only [Nat.cast_id] at h
    have he : (fun i => fib (n+(i+1))) = (fun i => fib (n+1+i)) := by
      funext i; congr 1; omega
    simp only [show ∀ i, fib (n+(i+1)) = fib (n+1+i) from fun i => congrFun he i] at h
    rw [h, ih, ih, show n+2*(k+1) = n+2*k+2 by omega, fib_add_two]
    congr 2
    omega

theorem doubling (n : ℕ) :
    fib (2*n+1) = fib n ^ 2 + fib (n+1) ^ 2 ∧
    fib (2*n) = 2 * fib n * fib (n+1) - fib n ^ 2 := by
  rw [fib_two_mul_add_one, fib_two_mul, Nat.mul_sub, sq, sq]
  constructor <;> ring_nf

end Fundamentals.Constructive
