import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Ring

/-! # §11.6 Sorting networks

A circuit is a fixed list of comparators. A layer of disjoint comparators
can be serialized in any fixed order. Here we reason about its values
independently of the scheduling of layers.
-/

namespace Algorithmics.SortingNetworks

abbrev Comparator (n : ℕ) := Fin n × Fin n
abbrev Network (n : ℕ) := List (Comparator n)

variable {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- The first wire receives the smaller value. -/
def compareSwap (p : Comparator n) (x : Fin n → α) : Fin n → α :=
  if x p.1 ≤ x p.2 then x else x ∘ Equiv.swap p.1 p.2

def run : Network n → (Fin n → α) → (Fin n → α)
  | [], x => x
  | p :: ps, x => run ps (compareSwap p x)

/-- A network never loses or duplicates an input, even if it fails to sort. -/
theorem permutation (s : Network n) (x : Fin n → α) :
    ∃ σ : Equiv.Perm (Fin n), run s x = x ∘ σ := by
  induction s generalizing x with
  | nil => exact ⟨Equiv.refl _, rfl⟩
  | cons p ps ih =>
    obtain ⟨σ, hσ⟩ := ih (compareSwap p x)
    rw [run, hσ, compareSwap]
    split
    · exact ⟨σ, rfl⟩
    · exact ⟨σ.trans (Equiv.swap p.1 p.2), rfl⟩

private theorem commutes_one (p : Comparator n) (x : Fin n → α) {f : α → β}
    (hf : Monotone f) :
    compareSwap p (f ∘ x) = f ∘ compareSwap p x := by
  by_cases h : x p.1 ≤ x p.2
  · simp [compareSwap, h, hf h]
  · have h' := hf (le_of_not_ge h)
    by_cases h'' : f (x p.1) ≤ f (x p.2)
    · have he := le_antisymm h'' h'
      simp only [compareSwap, Function.comp_apply, if_pos h'', if_neg h]
      funext i
      by_cases h₁ : i = p.1
      · simp [h₁, he]
      by_cases h₂ : i = p.2
      · simp [h₂, he]
      simp [Equiv.swap_apply_of_ne_of_ne h₁ h₂]
    · simp [compareSwap, h, h'', Function.comp_def]

/-- Monotone relabellings commute with the entire network, including ties. -/
theorem commutes (s : Network n) (x : Fin n → α) {f : α → β} (hf : Monotone f) :
    run s (f ∘ x) = f ∘ run s x := by
  induction s generalizing x with
  | nil => rfl
  | cons p ps ih => rw [run, run, commutes_one p x hf, ih]

/-- Input order constraints, for instance the two sorted halves of a merger. -/
def Ordered (R : Fin n → Fin n → Prop) (x : Fin n → α) :=
  ∀ i j, R i j → x i ≤ x j

/-- One-bit threshold applied uniformly to every wire. -/
def threshold (a x : α) : Fin 2 := if a ≤ x then 1 else 0

theorem threshold_mono (a : α) : Monotone (threshold a) := by
  intro x y h
  by_cases hx : a ≤ x
  · simp [threshold, hx, hx.trans h]
  · simp [threshold, hx]

/-- General zero-one theorem allowing input order constraints. -/
theorem threshold_test (R : Fin n → Fin n → Prop) (s : Network n)
    (test : ∀ x : Fin n → Fin 2, Ordered R x → Monotone (run s x))
    (x : Fin n → α) (hx : Ordered R x) : Monotone (run s x) := by
  intro i j hij
  by_contra h
  let f := threshold (run s x i)
  have hf : Monotone f := threshold_mono _
  have hx' : Ordered R (f ∘ x) := fun k l hkl => hf (hx k l hkl)
  have hbad := test _ hx' hij
  rw [commutes s x hf] at hbad
  simp [f, threshold, h] at hbad

/-- Proposition 11.6.1. Universal sorting iff sorting all binary inputs.
Permutation preservation is proved separately for every network above. -/
theorem zero_one (s : Network n) :
    (∀ (A : Type) [LinearOrder A] (x : Fin n → A), Monotone (run s x)) ↔
      (∀ x : Fin n → Fin 2, Monotone (run s x)) := by
  constructor
  · exact fun h => h (Fin 2)
  · intro test A inst x
    exact threshold_test (fun _ _ => False) s (fun y _ => test y) x (by
      intro i j hij; contradiction)

/-- Problem 11.14. A cut at k defines the two already sorted input blocks. -/
def blocks (k : ℕ) (i j : Fin n) : Prop :=
  i ≤ j ∧ ((i : ℕ) < k ↔ (j : ℕ) < k)

theorem merging_zero_one (s : Network n) (k : ℕ) :
    (∀ (A : Type) [LinearOrder A] (x : Fin n → A),
      Ordered (blocks k) x → Monotone (run s x)) ↔
      (∀ x : Fin n → Fin 2, Ordered (blocks k) x → Monotone (run s x)) := by
  constructor
  · exact fun h => h (Fin 2)
  · exact fun test _ _ => threshold_test (blocks k) s test

/-! ## §§11.6.2–3, Problems 11.15 and 11.17
A merger takes two sorted blocks of length 2^k. A sorter takes a single
block of that length. Cleared denominators keep all counts integral.
-/

def mergeSize : ℕ → ℕ
  | 0 => 1
  | k+1 => 2 * mergeSize k + (2^(k+1)-1)

def mergeDepth : ℕ → ℕ
  | 0 => 1
  | k+1 => mergeDepth k + 1

def sortSize : ℕ → ℕ
  | 0 => 0
  | k+1 => 2 * sortSize k + mergeSize k

def sortDepth : ℕ → ℕ
  | 0 => 0
  | k+1 => sortDepth k + mergeDepth k

theorem merge_counts (k : ℕ) :
    mergeSize k = 1 + 2^k*k ∧ mergeDepth k = 1 + k := by
  induction k with
  | zero => simp [mergeSize, mergeDepth]
  | succ k ih =>
    rw [mergeSize, mergeDepth, ih.1, ih.2]
    have h : 0 < 2^(k+1) := Nat.pow_pos (by decide)
    constructor
    · apply Nat.add_right_cancel (m := 1)
      rw [add_assoc, Nat.sub_add_cancel h, pow_succ]
      ring
    · omega

theorem sort_counts (k : ℕ) :
    4 * sortSize k + 4 + 2^k*k = 4*2^k + 2^k*k^2 ∧
      2 * sortDepth k = k^2 + k := by
  induction k with
  | zero => simp [sortSize, sortDepth]
  | succ k ih =>
    rw [sortSize, sortDepth, (merge_counts k).1, (merge_counts k).2, pow_succ]
    constructor
    · calc
        _ = 2*(4 * sortSize k + 4 + 2^k*k) + 4*2^k*k + 2*2^k := by ring
        _ = _ := by rw [ih.1]; ring
    · rw [mul_add, ih.2]; ring

end Algorithmics.SortingNetworks
