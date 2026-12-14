import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # §10.5.3. Probabilistic counting

The unbounded register starts at zero. A tick either increments it or
leaves it alone. Instead of storing the whole probability table we
propagate the expected value of a test function through each branch.
This also computes second moments and event probabilities.
-/
noncomputable section
namespace Algorithmics.Morris

def tick (p f : ℕ → ℝ) (i : ℕ) :=
  p i * f (i+1) + (1 - p i) * f i

def after (p : ℕ → ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, f => f 0
  | m+1, f => after p m (tick p f)

theorem constant (p : ℕ → ℝ) (m : ℕ) (b : ℝ) : after p m (fun _ => b) = b := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h : tick p (fun _ => b) = fun _ => b := by funext i; unfold tick; ring
    rw [after, h, ih]

theorem affine (p : ℕ → ℝ) (m : ℕ) (f g : ℕ → ℝ) (a b : ℝ) :
    after p m (fun i => f i + a * g i + b) =
      after p m f + a * after p m g + b := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    have h : tick p (fun i => f i + a * g i + b) =
        fun i => tick p f i + a * tick p g i + b := by funext i; unfold tick; ring
    rw [after, h, ih, after, after]

theorem monotone (p : ℕ → ℝ) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (m : ℕ)
    (f g : ℕ → ℝ) (h : ∀ i, f i ≤ g i) : after p m f ≤ after p m g := by
  induction m generalizing f g with
  | zero => exact h 0
  | succ m ih =>
    rw [after, after]
    exact ih _ _ fun i => add_le_add (mul_le_mul_of_nonneg_left (h _) (hp i).1)
      (mul_le_mul_of_nonneg_left (h _) (sub_nonneg.mpr (hp i).2))

/-- Equation 10.1 and the increment probability from Problem 10.8. -/
def estimate (ε : ℝ) (i : ℕ) := ((1 + ε)^i - 1) / ε
def advance (ε : ℝ) (i : ℕ) := ((1 + ε)^i)⁻¹

variable {ε : ℝ} (hε : 0 < ε)
include hε

theorem valid (i : ℕ) : 0 ≤ advance ε i ∧ advance ε i ≤ 1 := by
  have hb : 1 ≤ (1+ε)^i := one_le_pow₀ (by linarith)
  exact ⟨inv_nonneg.mpr (by linarith), inv_le_one_of_one_le₀ hb⟩

theorem jump (i : ℕ) : estimate ε (i+1) = estimate ε i + (1+ε)^i := by
  unfold estimate
  rw [pow_succ]
  field_simp
  ring

theorem tick_mean :
    tick (advance ε) (estimate ε) = fun i => estimate ε i + 1 := by
  funext i
  unfold tick advance
  rw [jump hε]
  have h : (1 + ε)^i ≠ 0 := pow_ne_zero i (by linarith)
  field_simp
  ring

/-- Problems 10.6 and 10.8. Unbiased at every finite time. -/
theorem unbiased (m : ℕ) : after (advance ε) m (estimate ε) = m := by
  induction m with
  | zero => simp [after, estimate]
  | succ m ih =>
    rw [after, tick_mean hε]
    simpa [ih] using affine (advance ε) m (estimate ε) (estimate ε) 0 1

theorem tick_square :
    tick (advance ε) (fun i => estimate ε i ^ 2) =
      fun i => estimate ε i ^ 2 + (2 + ε) * estimate ε i + 1 := by
  funext i
  unfold tick advance
  dsimp only
  rw [jump hε]
  have h : (1+ε)^i ≠ 0 := pow_ne_zero i (by linarith)
  unfold estimate
  field_simp
  ring

theorem second_moment (m : ℕ) :
    after (advance ε) m (fun i => estimate ε i ^ 2) =
      (m : ℝ)^2 + ε * m * (m-1) / 2 := by
  induction m with
  | zero => simp [after, estimate]
  | succ m ih =>
    rw [after, tick_square hε, affine, ih, unbiased hε, Nat.cast_succ]
    ring

/-- Problems 10.7 and 10.9. Mean squared estimation error, equal to variance. -/
theorem variance (m : ℕ) :
    after (advance ε) m (fun i => (estimate ε i - m)^2) =
      ε * m * (m-1) / 2 := by
  have h : (fun i => (estimate ε i - m)^2) =
      fun i => estimate ε i ^ 2 + (-2*(m : ℝ)) * estimate ε i + (m : ℝ)^2 := by
    funext i; ring
  rw [h, affine, second_moment hε, unbiased hε]
  ring

/-- An exact (distribution-free) confidence bound. The left side is
the probability of an error of magnitude at least d. -/
theorem tail (m : ℕ) {d : ℝ} (hd : 0 < d) :
    after (advance ε) m (fun i => if d^2 ≤ (estimate ε i - m)^2 then 1 else 0)
      ≤ (ε * m * (m-1) / 2) / d^2 := by
  let f := fun i => if d^2 ≤ (estimate ε i - m)^2 then (1 : ℝ) else 0
  have bound : after (advance ε) m (fun i => 0 + d^2 * f i + 0)
      ≤ after (advance ε) m (fun i => (estimate ε i - m)^2) := by
    apply monotone _ (valid hε)
    intro i
    dsimp [f]
    split <;> simp_all [sq_nonneg]
  rw [affine, constant, variance hε, zero_add, add_zero] at bound
  exact (le_div_iff₀ (pow_pos hd 2)).mpr (by rw [mul_comm]; exact bound)

omit hε in
theorem binary (m : ℕ) :
    after (fun i => ((2 : ℝ)^i)⁻¹) m (fun i => (2 : ℝ)^i - 1) = m ∧
    after (fun i => ((2 : ℝ)^i)⁻¹) m (fun i => ((2 : ℝ)^i - 1 - m)^2) =
      (m : ℝ) * (m-1) / 2 := by
  have h₁ : advance 1 = fun i => ((2 : ℝ)^i)⁻¹ := by funext i; simp [advance, one_add_one_eq_two]
  have h₂ : estimate 1 = fun i => (2 : ℝ)^i - 1 := by funext i; simp [estimate, one_add_one_eq_two]
  simpa [h₁, h₂] using
    And.intro (unbiased (ε := 1) zero_lt_one m) (variance (ε := 1) zero_lt_one m)

/-- Omitting division by ε makes the very first tick biased when ε < 1. -/
theorem no_rescaling (h : ε < 1) (p : ℕ → ℝ) (hp : p 0 ≤ 1) :
    after p 1 (fun i => (1 + ε)^i - 1) < 1 := by
  simp [after, tick]
  nlinarith

end Algorithmics.Morris
