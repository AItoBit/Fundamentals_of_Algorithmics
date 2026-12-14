import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # §§10.5.1 and 10.6.4. Independent Bernoulli trials

Equation 10.2 gives the binomial mass for exactly r successes among n
independent trials of common success probability p. For Buffon's
experiment the crossing probability is an input to the statistical model.
-/
noncomputable section
namespace Algorithmics.Amplification
open Finset Filter
open scoped Topology

def mass (p : ℝ) (n r : ℕ) := (n.choose r : ℝ) * (p^r * (1-p)^(n-r))

theorem normalized (p : ℝ) (n : ℕ) :
    ∑ r ∈ range (n+1), mass p n r = 1 := by
  have h := add_pow p (1-p) n
  rw [show p + (1-p) = 1 by ring, one_pow] at h
  exact Eq.trans (sum_congr rfl fun r _ => mul_comm _ _) h.symm

theorem mass_nonneg {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (n r : ℕ) :
    0 ≤ mass p n r := by
  unfold mass
  exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (pow_nonneg hp _)
    (pow_nonneg (sub_nonneg.mpr hu) _))

/-- Marking one success reduces the trial count by one. -/
theorem marked (p : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    (∑ r ∈ range (n+2), (r : ℝ) * mass p (n+1) r * f r) =
    ((n : ℝ)+1) * p * ∑ r ∈ range (n+1), mass p n r * f (r+1) := by
  rw [sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have h := congrArg (fun z : ℕ => (z : ℝ)) (Nat.succ_mul_choose_eq n r)
  simp only [Nat.cast_mul, Nat.cast_succ] at h
  simp only [mass, Nat.succ_sub_succ_eq_sub, pow_succ, Nat.cast_succ]
  linear_combination -(p^r * p * (1-p)^(n-r) * f (r+1)) * h

theorem mean (p : ℝ) (n : ℕ) :
    (∑ r ∈ range (n+1), (r : ℝ) * mass p n r) = n * p := by
  cases n with
  | zero => simp
  | succ n => simpa [normalized] using marked p n (fun _ => 1)

theorem second (p : ℝ) (n : ℕ) :
    (∑ r ∈ range (n+1), (r : ℝ)^2 * mass p n r) = (n*p)^2 + n*p*(1-p) := by
  cases n with
  | zero => simp
  | succ n =>
    have h := marked p n (fun r => r)
    simp only [Nat.cast_add, Nat.cast_one, mul_add, mul_one, sum_add_distrib] at h
    simp_rw [mul_comm (mass p n _) _, mean, normalized] at h
    rw [Nat.cast_succ]
    calc
      _ = ∑ r ∈ range (n+2), (r : ℝ) * mass p (n+1) r * r := by
        apply sum_congr rfl; intros; ring
      _ = _ := by rw [h]; ring

theorem variance (p : ℝ) (n : ℕ) :
    (∑ r ∈ range (n+1), ((r : ℝ)-n*p)^2 * mass p n r) = n*p*(1-p) := by
  calc
    _ = ∑ r ∈ range (n+1), ((r : ℝ)^2 * mass p n r -
        (2*n*p) * (r * mass p n r) + (n*p)^2 * mass p n r) := by
      apply sum_congr rfl; intros; ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum,
        second, mean, normalized]
      ring

/-- §10.5.1. Exact mean squared error for the observed crossing frequency. -/
theorem frequency_error (p : ℝ) {n : ℕ} (hn : 0 < n) :
    (∑ r ∈ range (n+1), ((r : ℝ)/n - p)^2 * mass p n r) = p*(1-p)/n := by
  have h : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    _ = ((n : ℝ)^2)⁻¹ * ∑ r ∈ range (n+1), ((r : ℝ)-n*p)^2 * mass p n r := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r _
      field_simp
    _ = _ := by rw [variance]; field_simp

/-- A majority of 2m+1 votes fails exactly when at most m votes are correct. -/
def error (p : ℝ) (m : ℕ) := ∑ r ∈ range (m+1), mass p (2*m+1) r

theorem three_votes (p : ℝ) :
    1 - error p 1 = p + p * (1-p) * (2*p-1) := by
  norm_num [error, mass, sum_range_succ, Nat.choose]
  ring

example : 1 - error (3/4) 1 = 27/32 := by rw [three_votes]; norm_num

theorem three_improve {p : ℝ} (hp : 1/2 < p) (hu : p < 1) :
    p < 1 - error p 1 := by
  rw [three_votes]
  exact lt_add_of_pos_right _ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))

/-- An elementary exponential tail bound, without a normal approximation.
For p = 1/2 + ε, the base 4p(1-p) is 1-4ε². -/
theorem error_bound {p : ℝ} (hp : 1/2 ≤ p) (hu : p ≤ 1) (m : ℕ) :
    error p m ≤ (1-p) * (4*p*(1-p))^m := by
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ 1-p := by linarith
  calc
    _ ≤ ∑ r ∈ range (m+1), ((2*m+1).choose r : ℝ) *
        (p^m * (1-p)^m * (1-p)) := by
      apply sum_le_sum
      intro r hr
      have h : r ≤ m := Nat.le_of_lt_succ (mem_range.mp hr)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hpow := pow_le_pow_left₀ hq (show 1-p ≤ p by linarith) (m-r)
      rw [show 2*m+1-r = m-r + m + 1 by omega, pow_succ, pow_add]
      calc
        _ ≤ p^r * (p^(m-r) * (1-p)^m * (1-p)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hpow (pow_nonneg hq _)) hq) (pow_nonneg hp0 _)
        _ = _ := by rw [← mul_assoc, ← mul_assoc, ← pow_add, Nat.add_sub_of_le h]
    _ = _ := by
      rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose_halfway, Nat.cast_pow,
        mul_pow, mul_pow]
      norm_num
      ring

theorem amplification {p : ℝ} (hp : 1/2 < p) (hu : p ≤ 1) :
    Tendsto (error p) atTop (𝓝 0) := by
  have hp0 : 0 ≤ p := by linarith
  have hb : 0 ≤ 4*p*(1-p) :=
    mul_nonneg (mul_nonneg (by norm_num) hp0) (sub_nonneg.mpr hu)
  have he : 4*p*(1-p) < 1 := by nlinarith [sq_pos_of_pos (show 0 < p-1/2 by linarith)]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hb he).const_mul (1-p)
  rw [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun m => sum_nonneg fun r _ => mass_nonneg hp0 hu _ _) (error_bound hp.le hu)


/-- Conditioning on the last independent trial. -/
theorem mass_step (p : ℝ) (n r : ℕ) :
    mass p (n+1) (r+1) = p * mass p n r + (1-p) * mass p n (r+1) := by
  by_cases h : r < n
  · have hs : n-r = n-(r+1)+1 := by omega
    simp only [mass, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, hs,
      pow_succ]
    ring
  · have h₀ := Nat.choose_eq_zero_of_lt (show n < r+1 by omega)
    simp only [mass, Nat.choose_succ_succ, Nat.cast_add, Nat.succ_sub_succ_eq_sub, h₀,
      Nat.cast_zero, pow_succ]
    ring

def below (p : ℝ) (n k : ℕ) := ∑ r ∈ range k, mass p n r

theorem below_step (p : ℝ) (n k : ℕ) :
    below p (n+1) (k+1) = p * below p n k + (1-p)*below p n (k+1) := by
  unfold below
  rw [sum_range_succ', sum_range_succ' (mass p n) k]
  simp_rw [mass_step, sum_add_distrib, ← mul_sum]
  have h : mass p (n+1) 0 = (1-p) * mass p n 0 := by
    simp [mass, pow_succ, mul_comm]
  rw [h]
  ring

/-- Problem 10.23. With a fair tiebreaker, an even vote has exactly the
same error probability as a majority vote with one fewer trial. -/
theorem fair_tiebreak (p : ℝ) (m : ℕ) :
    below p (2*m+2) (m+1) + mass p (2*m+2) (m+1) / 2 = error p m := by
  have symmetry : (1-p) * mass p (2*m+1) (m+1) = p * mass p (2*m+1) m := by
    unfold mass
    rw [Nat.choose_symm_half, show 2*m+1-(m+1) = m by omega,
      show 2*m+1-m = m+1 by omega, pow_succ, pow_succ]
    ring
  have h : below p (2*m+1) (m+1) = below p (2*m+1) m + mass p (2*m+1) m :=
    sum_range_succ _ _
  change _ = below p (2*m+1) (m+1)
  rw [below_step, mass_step, symmetry, h]
  ring
end Algorithmics.Amplification
