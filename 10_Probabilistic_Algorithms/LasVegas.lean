import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # §§10.2–4 and 10.7. Random choices, retries and universal hashing -/
namespace Algorithmics.Randomized
open Finset Filter
open scoped Topology

/-- §10.3. Averaging over instances for each fixed seed and averaging
over seeds for each fixed instance give the same *joint* total. -/
theorem joint_time {I S : Type*} [Fintype I] [Fintype S] (cost : I → S → ℕ) :
    (∑ i, ∑ s, cost i s) = ∑ s, ∑ i, cost i s := sum_comm

/-- §10.4. A deterministic finite-state generator is eventually periodic.
A transient is possible unless stronger hypotheses are imposed on f. -/
theorem period {X Y : Type*} [Fintype X] (f : X → X) (g : X → Y) (seed : X) :
    ∃ start d : ℕ, 0 < d ∧ start+d ≤ Fintype.card X ∧
      ∀ k : ℕ, g (f^[start+k+d] seed) = g (f^[start+k] seed) := by
  let seq : Fin (Fintype.card X + 1) → X := fun i => f^[i.val] seed
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt seq (by simp)
  have pair : ∃ a b : Fin (Fintype.card X+1), a.val < b.val ∧ seq a = seq b := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,he⟩
    · exact ⟨j,i,h,he.symm⟩
  obtain ⟨a,b,hab,h⟩ := pair
  refine ⟨a.val, b.val-a.val, by omega, by omega, ?_⟩
  intro k
  rw [show a.val+k+(b.val-a.val) = k+b.val by omega, Nat.add_comm a.val k,
    Function.iterate_add_apply, Function.iterate_add_apply]
  exact congrArg (fun x => g (f^[k] x)) h.symm

/-- Problem 10.1. Reject equal pairs from independent flips with bias p.
The two accepted orders have equal conditional probabilities. -/
theorem fair_coin {p : ℝ} (hp : 0 < p) (hu : p < 1) :
    p*(1-p) / (p*(1-p) + (1-p)*p) = 1/2 ∧
    (1-p)*p / (p*(1-p) + (1-p)*p) = 1/2 := by
  have h : p*(1-p) + (1-p)*p ≠ 0 :=
    (add_pos (mul_pos hp (by linarith)) (mul_pos (by linarith) hp)).ne'
  constructor <;> apply (div_eq_iff h).mpr <;> ring

/-- §§10.2 and 10.7. Failure is represented by none. -/
def retry (trial : S → Option α) : List S → Option α
  | [] => none
  | s::ss => match trial s with
    | some x => some x
    | none => retry trial ss

theorem retry_sound (trial : S → Option α) (correct : α → Prop)
    (safe : ∀ s x, trial s = some x → correct x)
    (seeds : List S) (x : α) (h : retry trial seeds = some x) : correct x := by
  induction seeds with
  | nil => simp [retry] at h
  | cons s ss ih =>
    cases ht : trial s with
    | none => exact ih (by simpa [retry,ht] using h)
    | some y =>
      have hy : y = x := by simpa [retry,ht] using h
      exact safe s x (hy ▸ ht)

/-- Expected cost of at most k independent trials with success probability
p and conditional costs s (success) and f (failure). -/
noncomputable def capped (p s f : ℝ) : ℕ → ℝ
  | 0 => 0
  | k+1 => p * s + (1-p) * (f + capped p s f k)

theorem capped_cost {p : ℝ} (hp : 0 < p) (s f : ℝ) (k : ℕ) :
    capped p s f k = (s + (1-p)/p * f) * (1-(1-p)^k) := by
  induction k with
  | zero => simp [capped]
  | succ k ih =>
    rw [capped, ih, pow_succ]
    field_simp
    ring

/-- Equation 10.4. The expected cost of an uncapped run is the limit
of the finite budgets. The conditional costs can be different. -/
theorem retry_cost {p : ℝ} (hp : 0 < p) (hu : p ≤ 1) (s f : ℝ) :
    Tendsto (capped p s f) atTop (𝓝 (s + (1-p)/p * f)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hu)
    (show 1-p < 1 by linarith)
  have e := (h.const_sub 1).const_mul (s+(1-p)/p*f)
  rw [sub_zero, mul_one] at e
  rw [show capped p s f = fun k => (s + (1-p)/p * f) * (1-(1-p)^k) from
    funext (capped_cost hp s f)]
  exact e

/-- §10.6.3. Even a small false-acceptance rate may give a large posterior
error if true positives are rare. Here both kinds of acceptance are equally likely. -/
theorem posterior_half {p q : ℝ} (hp : 0 < p) (h : (1-p)*q = p) :
    (1-p)*q / (p+(1-p)*q) = 1/2 := by
  rw [h]
  exact (div_eq_iff (by linarith : p+p ≠ 0)).mpr (by ring)

section Hashing
variable {U B S : Type*} [Fintype S] [Fintype B] [DecidableEq U] [DecidableEq B]

/-- §10.7.3. The seed is sampled uniformly. Clearing denominators
avoids rounding errors in the 1/N bound. -/
def universal (H : S → U → B) : Prop :=
  ∀ x y, x ≠ y →
    Fintype.card B * (univ.filter (fun s => H s x = H s y)).card ≤ Fintype.card S

def collisions (H : S → U → B) (keys : Finset U) (x : U) (s : S) :=
  ((keys.erase x).filter (fun y => H s x = H s y)).card

/-- At most (m-1)/N expected collisions for a fixed identifier, with
no independence assumption on collisions of different pairs. -/
theorem collision_bound (H : S → U → B) (hu : universal H)
    (keys : Finset U) {x : U} (hx : x ∈ keys) :
    Fintype.card B * (∑ s, collisions H keys x s) ≤ (keys.card-1) * Fintype.card S := by
  unfold collisions
  simp_rw [card_filter]
  rw [sum_comm, mul_sum, ← card_erase_of_mem hx]
  calc
    _ ≤ ∑ _y ∈ keys.erase x, Fintype.card S := by
      apply sum_le_sum
      intro y hy
      rw [← card_filter]
      exact hu x y (mem_erase.mp hy).1.symm
    _ = _ := by simp

/-- Problem 10.33. Size of the full family of maps from a labels to N buckets. -/
theorem all_maps (a N : ℕ) : Fintype.card (Fin a → Fin N) = N^a := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

end Hashing
end Algorithmics.Randomized
