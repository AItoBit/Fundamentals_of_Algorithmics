import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Perm

/-! # §1.7.3. Basic combinatorics

Finite sets model unordered samples and equivalences model permutations.
All coefficient bounds use exact integer arithmetic.
-/
namespace Algorithmics.Counting

open Finset

/-- Definition 1.7.18. Arrangements of n distinct labels. -/
theorem permutations (n : ℕ) :
    Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
  rw [Fintype.card_perm, Fintype.card_fin]

/-- Definition 1.7.19. Each r-element subset occurs exactly once. -/
theorem combinations (n r : ℕ) :
    ((range n).powersetCard r).card = n.choose r := by
  rw [card_powersetCard, card_range]

/-- Equation 1.1. Allowing order multiplies the count by r!. -/
theorem ordered_choices (n r : ℕ) :
    n.descFactorial r = r.factorial * n.choose r :=
  Nat.descFactorial_eq_factorial_mul_choose n r

theorem factorial_formula {n r : ℕ} (hr : r ≤ n) :
    n.choose r = n.factorial / (r.factorial * (n-r).factorial) :=
  Nat.choose_eq_factorial_div_factorial hr

theorem impossible {n r : ℕ} (h : n < r) : n.choose r = 0 :=
  Nat.choose_eq_zero_of_lt h

theorem pascal (n r : ℕ) :
    (n+1).choose (r+1) = n.choose r + n.choose (r+1) :=
  Nat.choose_succ_succ n r

/-- Theorem 1.7.20, including n = 0 and arbitrary commutative semirings. -/
theorem newton {R : Type*} [CommSemiring R] (x : R) (n : ℕ) :
    (1+x)^n = ∑ r ∈ range (n+1), (n.choose r : R) * x^r := by
  rw [add_comm, add_pow]
  simp [mul_comm]

theorem row_sum (n : ℕ) : (∑ r ∈ range (n+1), n.choose r) = 2^n :=
  Nat.sum_range_choose n

/-- Specializing to -1 gives equality of the even and odd totals. -/
theorem parity_balance {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ range (n+1), if Even r then (n.choose r : ℤ) else 0) =
    ∑ r ∈ range (n+1), if Even r then 0 else (n.choose r : ℤ) := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  refine Eq.trans ?_ (Int.alternating_sum_range_choose_of_ne hn.ne')
  refine sum_congr rfl fun r _ => ?_
  rcases Nat.even_or_odd r with he | ho
  · simp [he, he.neg_one_pow]
  · simp [Nat.not_even_iff_odd.mpr ho, ho.neg_one_pow]

/-- Problem 1.41. No upper restriction on r is needed. -/
theorem coefficient_bound (n r : ℕ) (hn : 0 < n) :
    n.choose r ≤ 2^(n-1) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      cases r with
      | zero => decide
      | succ r =>
        cases r with
        | zero => decide
        | succ r => rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _
    | succ n =>
      cases r with
      | zero => simp [Nat.one_le_pow]
      | succ r =>
        rw [pascal, Nat.succ_sub_one, pow_succ]
        have h₁ := ih r (Nat.succ_pos n)
        have h₂ := ih (r+1) (Nat.succ_pos n)
        simp only [Nat.succ_sub_one] at h₁ h₂
        omega

/-- Problem 1.42, multiplied through by the positive denominator 2n+1. -/
theorem central_bound (n : ℕ) : 4^n ≤ (2*n+1) * (2*n).choose n :=
  Nat.four_pow_le_two_mul_add_one_mul_central_binom n

/-- Problem 1.43. Count sets with one distinguished element by choosing it first.
The zero term is harmless. -/
theorem distinguished (n : ℕ) :
    (∑ r ∈ range (n+1), r * n.choose r) = n * 2^(n-1) := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ', zero_mul, add_zero, Nat.succ_sub_one, ← row_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_comm (r+1), ← Nat.succ_mul_choose_eq]

end Algorithmics.Counting
