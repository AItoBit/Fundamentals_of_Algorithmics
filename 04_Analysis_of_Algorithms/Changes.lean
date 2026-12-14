import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # §4.7.4 Example 4.7.13
Write t(i) = T(n₀ bⁱ), B = bᵏ, a = number of subproblems and
c = the original cost coefficient times n₀ᵏ. Thus the toll at level i
is c Bⁱ. The exact solution and the three two-sided growth bounds hold
on that progression without a monotonicity assumption.
-/

namespace Algorithmics.Changes

variable {a B c : ℝ} {t : ℕ → ℝ}

/-- Equation 4.29 after the logarithmic change of variable. -/
def Recurs (t : ℕ → ℝ) (a B c : ℝ) :=
  ∀ i : ℕ, t (i+1) = a * t i + c * B^(i+1)

theorem change_variable (T : ℕ → ℝ) (b n₀ k : ℕ)
    (h : ∀ i : ℕ, T (n₀ * b^(i+1)) = a * T (n₀ * b^i) + c * ((n₀ : ℝ) * b^(i+1))^k) :
    Recurs (fun i => T (n₀ * b^i)) a ((b : ℝ)^k) (c * n₀^k) := by
  intro i
  dsimp only
  rw [h, mul_pow, ← pow_mul, mul_comm (i+1) k, pow_mul, mul_assoc]

/-- Equations 4.30–4.31. -/
theorem distinct (h : Recurs t a B c) (hab : a ≠ B) (i : ℕ) :
    t i = (t 0 - c*B/(B-a))*a^i + c*B/(B-a)*B^i := by
  have hn := sub_ne_zero.mpr hab.symm
  induction i with
  | zero => ring
  | succ i ih =>
    rw [h, ih, pow_succ, pow_succ]
    field_simp
    ring

/-- Equation 4.32. A double root supplies the linear factor. -/
theorem coincident (h : Recurs t B B c) (i : ℕ) :
    t i = (t 0 + c*i)*B^i := by
  induction i with
  | zero => simp
  | succ i ih => rw [h, ih, pow_succ, Nat.cast_succ]; ring

/-- Explicit positive constants on all levels i ≥ 1. -/
def Order (u v : ℕ → ℝ) :=
  ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ i : ℕ, 1 ≤ i → l*v i ≤ u i ∧ u i ≤ U*v i

/-- Equation 4.33, first case. -/
theorem toll_dominates (h : Recurs t a B c) (ht : 0 < t 0) (hc : 0 < c)
    (ha : 0 < a) (hab : a < B) : Order t (fun i => B^i) := by
  have hB := ha.trans hab
  have hp : ∀ n, 0 < t n := by
    intro n
    induction n with
    | zero => exact ht
    | succ n ih => rw [h]; positivity
  have hd : 0 < c * B / (B-a) := div_pos (by positivity) (sub_pos.mpr hab)
  refine ⟨c, t 0 + c*B/(B-a), hc, by positivity, ?_⟩
  rintro (_|i) hi
  · omega
  constructor
  · rw [h]; exact le_add_of_nonneg_left (mul_pos ha (hp i)).le
  · rw [distinct h hab.ne, add_mul]
    exact add_le_add_right (mul_le_mul (sub_le_self _ hd.le)
      (pow_le_pow_left₀ ha.le hab.le _) (by positivity) ht.le) _

/-- Equation 4.33, second case. -/
theorem balanced (h : Recurs t B B c) (ht : 0 < t 0) (hc : 0 < c) (hB : 0 < B) :
    Order t (fun i => (i : ℝ)*B^i) := by
  refine ⟨c, t 0 + c, hc, by positivity, ?_⟩
  intro i hi
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  rw [coincident h, ← mul_assoc, ← mul_assoc]
  constructor
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ht.le) (by positivity)
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith

/-- Equation 4.33, third case. -/
theorem branches_dominate (h : Recurs t a B c) (ht : 0 < t 0) (hc : 0 < c)
    (hB : 0 < B) (hba : B < a) : Order t (fun i => a^i) := by
  have hd : c*B/(B-a) < 0 := div_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hba)
  have ha := hB.trans hba
  refine ⟨t 0, t 0 - c*B/(B-a), ht, by linarith, ?_⟩
  intro i _
  rw [distinct h hba.ne' i, sub_mul]
  constructor
  · linarith [mul_le_mul_of_nonpos_left
      (pow_le_pow_left₀ hB.le hba.le i) hd.le]
  · exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg hd.le (by positivity))

/-- The supercritical envelope aⁱ in the original variable n/n₀ = bⁱ. -/
theorem power_identity {b : ℝ} (hb : 1 < b) (ha : 0 < a) (i : ℕ) :
    (b^i : ℝ) ^ Real.logb b a = a^i := by
  have hp : 0 < b := by linarith
  rw [← Real.rpow_natCast_mul hp.le, mul_comm, Real.rpow_mul_natCast hp.le,
    Real.rpow_logb hp hb.ne' ha]

/-- The balanced envelope i·Bⁱ in the original variable. -/
theorem logarithm_identity {b : ℝ} (hb : 1 < b) (i k : ℕ) :
    Real.logb b (b^i) * (b^i)^k = i * (b^k)^i := by
  rw [Real.logb_pow, Real.logb_self_eq_one hb, mul_one, ← pow_mul, mul_comm i k, pow_mul]

/-- The inequality variant following Equation 4.33. -/
theorem majorize {u : ℕ → ℝ} (hu : ∀ n, u (n+1) ≤ a*u n + c*B^(n+1))
    (h : Recurs t a B c) (h₀ : u 0 ≤ t 0) (ha : 0 ≤ a) (i : ℕ) : u i ≤ t i := by
  induction i with
  | zero => exact h₀
  | succ i ih =>
    rw [h]
    exact (hu i).trans (add_le_add_right (mul_le_mul_of_nonneg_left ih ha) _)

/-- Interpolation between samples. Monotonicity is required only above
the first sample, with a bounded growth step for the comparison function. -/
theorem interpolate {T F : ℕ → ℝ} {size : ℕ → ℕ} {D : ℝ}
    (ht : ∀ i n, 1 ≤ i → size i ≤ n → n ≤ size (i+1) →
      T (size i) ≤ T n ∧ T n ≤ T (size (i+1)))
    (hf : ∀ i n, 1 ≤ i → size i ≤ n → n ≤ size (i+1) →
      F (size i) ≤ F n ∧ F n ≤ F (size (i+1)))
    (hd : 0 < D) (hs : ∀ i, 1 ≤ i → F (size (i+1)) ≤ D*F (size i))
    (cover : ∀ n ≥ size 1, ∃ i ≥ 1, size i ≤ n ∧ n ≤ size (i+1))
    (h : Order (fun i => T (size i)) (fun i => F (size i))) :
    ∃ l U : ℝ, 0 < l ∧ 0 < U ∧ ∀ n ≥ size 1, l*F n ≤ T n ∧ T n ≤ U*F n := by
  obtain ⟨l, U, hl, hU, h⟩ := h
  refine ⟨l/D, U*D, by positivity, by positivity, ?_⟩
  intro n hn
  obtain ⟨i, hi, h₁, h₂⟩ := cover n hn
  obtain ⟨ht₁, ht₂⟩ := ht i n hi h₁ h₂
  obtain ⟨hf₁, hf₂⟩ := hf i n hi h₁ h₂
  constructor
  · refine le_trans ?_ ((h i hi).1.trans ht₁)
    rw [div_mul_eq_mul_div, div_le_iff₀ hd]
    calc
      _ ≤ l*(D*F (size i)) := mul_le_mul_of_nonneg_left (hf₂.trans (hs i hi)) hl.le
      _ = _ := by ring
  · refine le_trans (ht₂.trans (h (i+1) (by omega)).2) ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hs i hi).trans (mul_le_mul_of_nonneg_left hf₁ hd.le)) hU.le

end Algorithmics.Changes
