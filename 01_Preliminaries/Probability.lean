import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # §1.7.4. Finite probability and random variables

Events are finite sets of possible outcomes. Point weights need not be
equal. Conditional probability is used under a nonzero denominator.
-/
noncomputable section
namespace Algorithmics.Probability

open Finset

structure Law (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ i, 0 ≤ weight i
  normalized : ∑ i, weight i = 1

namespace Law

variable {Ω : Type*} [Fintype Ω] (P : Law Ω) (A B : Finset Ω)

def prob := ∑ i ∈ A, P.weight i

theorem prob_nonneg : 0 ≤ P.prob A := sum_nonneg fun i _ => P.nonneg i

theorem certain : P.prob univ = 1 := P.normalized

theorem impossible : P.prob ∅ = 0 := sum_empty

section
variable [DecidableEq Ω]

theorem exclusive_sum (h : Disjoint A B) :
    P.prob (A ∪ B) = P.prob A + P.prob B := sum_union h

theorem complement : P.prob Aᶜ = 1 - P.prob A := by
  apply eq_sub_iff_add_eq.mpr
  exact (sum_compl_add_sum A P.weight).trans P.normalized

theorem prob_le_one : P.prob A ≤ 1 := by
  have h := P.prob_nonneg Aᶜ
  rw [P.complement] at h
  exact sub_nonneg.mp h

theorem inclusion_exclusion :
    P.prob (A ∪ B) = P.prob A + P.prob B - P.prob (A ∩ B) :=
  eq_sub_iff_add_eq.mpr sum_union_inter

def given := P.prob (A ∩ B) / P.prob B

def independent : Prop := P.prob (A ∩ B) = P.prob A * P.prob B

theorem conditional_iff (h : P.prob B ≠ 0) :
    P.given A B = P.prob A ↔ P.independent A B :=
  div_eq_iff h

/-- Problem 1.45. This is an equivalence even with zero-probability events. -/
theorem exclusive_independent (h : Disjoint A B) :
    P.independent A B ↔ P.prob A = 0 ∨ P.prob B = 0 := by
  rw [independent, disjoint_iff_inter_eq_empty.mp h, P.impossible, eq_comm, mul_eq_zero]

end

def expectation (X : Ω → ℝ) := ∑ i, X i * P.weight i

def variance (X : Ω → ℝ) := P.expectation (fun i => (X i - P.expectation X)^2)

def mass (X : Ω → ℝ) (x : ℝ) :=
  P.prob (univ.filter fun i => X i = x)

/-- Group point weights by values of a random variable. -/
theorem expectation_by_value (X : Ω → ℝ) :
    P.expectation X = ∑ x ∈ univ.image X, x * P.mass X x := by
  let f := fun i => X i * P.weight i
  have h : ∀ i ∈ (univ : Finset Ω), X i ∈ univ.image X :=
    fun i hi => mem_image_of_mem X hi
  unfold expectation
  rw [← sum_fiberwise_of_maps_to h f]
  refine sum_congr rfl fun x _ => ?_
  rw [mass, prob, mul_sum]
  exact sum_congr rfl fun i hi => by simp [f, (mem_filter.mp hi).2]

theorem expectation_add (X Y : Ω → ℝ) :
    P.expectation (fun i => X i + Y i) = P.expectation X + P.expectation Y := by
  simp [expectation, add_mul, sum_add_distrib]

theorem variance_nonneg (X : Ω → ℝ) : 0 ≤ P.variance X :=
  sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (P.nonneg i)

theorem variance_identity (X : Ω → ℝ) :
    P.variance X = P.expectation (fun i => X i ^ 2) - P.expectation X ^ 2 := by
  let μ := P.expectation X
  have h (i : Ω) : (X i - μ)^2 * P.weight i =
      X i ^ 2 * P.weight i - (2*μ) * (X i * P.weight i) + μ^2 * P.weight i := by ring
  change (∑ i, (X i - μ)^2 * P.weight i) = (∑ i, X i ^ 2 * P.weight i) - μ^2
  simp_rw [h]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, P.normalized]
  change _ - 2*μ*μ + μ^2 * 1 = _
  ring

end Law

private theorem five : (univ : Finset (Fin 5)) = {0,1,2,3,4} := by decide

def uniformFive : Law (Fin 5) where
  weight _ := 1/5
  nonneg _ := by norm_num
  normalized := by norm_num

def divisible (d : ℕ) := univ.filter (fun i : Fin 5 => d ∣ i.val + 1)

/-- Problem 1.46. Under the uniform law on 1, …, 5, no value is divisible by 6. -/
theorem five_outcomes :
    uniformFive.prob (divisible 2) = 2/5 ∧
    uniformFive.prob (divisible 3) = 1/5 ∧
    uniformFive.prob (divisible 2 ∩ divisible 3) = 0 ∧
    ¬ uniformFive.independent (divisible 2) (divisible 3) := by
  have a : divisible 2 = {1,3} := by decide
  have b : divisible 3 = {2} := by decide
  have c : divisible 2 ∩ divisible 3 = ∅ := by decide
  unfold Law.independent
  rw [c, a, b]
  have h : ({1,3} : Finset (Fin 5)).card = 2 := by decide
  norm_num [Law.prob, uniformFive, h]

/-- Figure 1.10. Outcomes are indexed in the order of the table. -/
def raceWeight (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 2/20
  | 1 => 1/20
  | 2 => 5/20
  | 3 => 10/20
  | _ => 2/20

def winnings (i : Fin 5) : ℝ :=
  match i.val with
  | 0 => 50
  | 1 => 100
  | 2 => -30
  | 3 => -30
  | _ => 15

private theorem sum_five (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + (f 1 + (f 2 + (f 3 + f 4))) := by
  rw [five, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]

def race : Law (Fin 5) where
  weight := raceWeight
  nonneg i := by unfold raceWeight; split <;> norm_num
  normalized := by rw [sum_five]; norm_num [raceWeight]

theorem mean_winnings : race.expectation winnings = -11 := by
  rw [Law.expectation, sum_five]
  norm_num [race, raceWeight, winnings]

theorem variance_winnings : race.variance winnings = 1326.5 := by
  rw [Law.variance_identity, mean_winnings, Law.expectation, sum_five]
  norm_num [race, raceWeight, winnings]

/-- Problem 1.47. Verify the rounding of the 99% normal approximation.
The multiplier 2.576 is supplied by the normal table. This is not a
claim that the discrete 50-race experiment has exactly 99% coverage. -/
theorem normal_approximation_rounding :
    let μ := race.expectation winnings;
    let r := 2.576 * Real.sqrt (race.variance winnings / 50);
    -24.35 < μ - r ∧ μ - r < -24.25 ∧ 2.25 < μ + r ∧ μ + r < 2.35 := by
  rw [mean_winnings, variance_winnings]
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 1326.5 / 50 by norm_num)
  have hn := Real.sqrt_nonneg (1326.5 / 50)
  have h₁ : 5.15 < Real.sqrt (1326.5 / 50) := by nlinarith
  have h₂ : Real.sqrt (1326.5 / 50) < 5.16 := by nlinarith
  dsimp
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end Algorithmics.Probability
