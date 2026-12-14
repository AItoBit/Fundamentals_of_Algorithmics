import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

/-! # §10.6.1. Freivalds' test

A subset S is the support of the random binary row vector. Multiplication
uses the cheap association (XA)B. For an incorrect product, toggling one
fixed erroneous row injects accepting choices into rejecting choices.
-/
namespace Algorithmics.Freivalds
open Finset Matrix

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [Ring R]
variable (A B C : Matrix ι ι R)

def mask (S : Finset ι) (i : ι) : R := if i ∈ S then 1 else 0

def test (S : Finset ι) : Prop :=
  vecMul (vecMul (mask S) A) B = vecMul (mask S) C

theorem correct_product (h : A * B = C) (S : Finset ι) : test A B C S := by
  rw [test, vecMul_vecMul, h]

theorem rejection_sound (S : Finset ι) (h : ¬test A B C S) : A * B ≠ C :=
  fun hc => h (correct_product A B C hc S)

theorem test_iff (S : Finset ι) :
    test A B C S ↔ ∑ i ∈ S, (A * B - C) i = 0 := by
  rw [test, vecMul_vecMul, ← sub_eq_zero, ← vecMul_sub, vecMul_eq_sum]
  simp [mask, ite_smul, sum_ite_mem]

def toggle (i : ι) (S : Finset ι) := if i ∈ S then S.erase i else insert i S

omit [Fintype ι] in
theorem toggle_twice (i : ι) : Function.Involutive (toggle i) := by
  intro S
  by_cases h : i ∈ S
  · simp [toggle, h, insert_erase h]
  · simp [toggle, h, erase_insert h]

theorem paired_rejection {i : ι} (hi : (A * B - C) i ≠ 0) {S : Finset ι}
    (h : test A B C S) : ¬test A B C (toggle i S) := by
  rw [test_iff] at h ⊢
  intro ht
  apply hi
  unfold toggle at ht
  split at ht
  next hin =>
    have e := sum_erase_add S (fun j => (A * B - C) j) hin
    rw [ht, zero_add, h] at e
    exact e
  next hout =>
    rw [sum_insert hout, h, add_zero] at ht
    exact ht

variable [DecidableEq R]

instance testDecidable (S : Finset ι) : Decidable (test A B C S) := by
  unfold test
  infer_instance

def accepted : Finset (Finset ι) := univ.filter (test A B C)

/-- Under a uniform binary vector, the false acceptance rate is at most 1/2. -/
theorem error_bound (h : A * B ≠ C) :
    2 * (accepted A B C).card ≤ 2 ^ Fintype.card ι := by
  have hn : ∃ i, (A * B - C) i ≠ 0 := by
    by_contra! hzero
    apply h
    apply sub_eq_zero.mp
    ext i j
    exact congrFun (hzero i) j
  obtain ⟨i, hi⟩ := hn
  have hh : (accepted A B C).card ≤ (accepted A B C)ᶜ.card := by
    apply card_le_card_of_injOn (toggle i) _ (toggle_twice i).injective.injOn
    intro S hS
    simp [accepted] at hS ⊢
    exact paired_rejection A B C hi hS
  have ub := card_le_univ (accepted A B C)
  rw [card_compl, Fintype.card_finset] at hh
  rw [Fintype.card_finset] at ub
  omega

/-- A false acceptance after k independent trials is a length-k sequence
of accepting subsets. Count it relative to all sequences of subsets. -/
theorem repeated_error (h : A * B ≠ C) (k : ℕ) :
    2^k * Fintype.card (Fin k → ↥(accepted A B C)) ≤
      Fintype.card (Fin k → Finset ι) := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_coe, Fintype.card_finset, ← mul_pow]
  exact Nat.pow_le_pow_left (error_bound A B C h) k

end Algorithmics.Freivalds
