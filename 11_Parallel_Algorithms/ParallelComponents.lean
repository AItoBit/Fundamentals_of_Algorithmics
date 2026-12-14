import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation
import Mathlib.Order.Fin.Basic

/-! # §11.4.2 Parallel connected components
We work on the quotient graph of current labels. Two successive minima,
first per vertex and then per class, are represented by a single minimum
over all crossing edges of that class. A final pointer chase coalesces
all labels that chose one another. Each unfinished class at least doubles.
-/

open Relation

namespace Algorithmics.ParallelComponents

variable {V : Type*} [Fintype V] [LinearOrder V]

def rounds (V : Type*) [Fintype V] := Nat.clog 2 (Fintype.card V)

/-- The label returned after k pointer doublings and the final minimum. -/
def representative (f : V → V) (x : V) : V :=
  let z := f^[2^rounds V] x
  min z (f z)

/-- The final minimum is independent of which end of a two-cycle is
visited. The proof uses a repeated vertex and monotonicity of the minimum. -/
theorem coalesce (f : V → V) (h : ∀ i, f (f i) ≤ i) (x : V) :
    representative f x = representative f (f x) := by
  let u := fun i : ℕ => min (f^[i] x) (f (f^[i] x))
  have hu : Antitone u := by
    apply antitone_nat_of_succ_le
    intro i
    dsimp only [u]
    rw [Function.iterate_succ_apply']
    exact le_min ((min_le_right _ _).trans (h _)) (min_le_left _ _)
  let N := 2^rounds V
  have hn : Fintype.card V ≤ N := Nat.le_pow_clog (by decide : 1 < 2) _
  have repeatAt : ∃ i j : ℕ, i < j ∧ j ≤ N ∧ f^[i] x = f^[j] x := by
    obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun i : Fin (N+1) => f^[i.val] x) (by rw [Fintype.card_fin]; omega)
    rcases lt_or_gt_of_ne hne with hi|hi
    · exact ⟨i, j, hi, Nat.le_of_lt_succ j.isLt, he⟩
    · exact ⟨j, i, hi, Nat.le_of_lt_succ i.isLt, he.symm⟩
  obtain ⟨i,j,hij,hj,he⟩ := repeatAt
  have hs : u N = u (N-i+j) := by
    have e : f^[N] x = f^[N-i+j] x := by
      rw [Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact congrArg (fun z => min z (f z)) e
  have e : u N = u (N+1) :=
    le_antisymm (hs.le.trans (hu (by omega))) (hu (by omega))
  simpa only [u, representative, N, Function.iterate_succ_apply] using e

variable (E : V → V → Prop)

/-- Neighbouring distinct labels of the quotient graph. -/
noncomputable def neighbors (lab : V → V) (a : V) : Finset V := by
  classical
  exact Finset.univ.filter (fun b => a ≠ b ∧ ∃ i j, E i j ∧ lab i = a ∧ lab j = b)

theorem mem_neighbors {lab : V → V} {a b : V} :
    b ∈ neighbors E lab a ↔ a ≠ b ∧ ∃ i j, E i j ∧ lab i = a ∧ lab j = b := by
  classical
  simp [neighbors]

noncomputable def hook (lab : V → V) (a : V) : V := by
  classical
  exact if h : (neighbors E lab a).Nonempty then (neighbors E lab a).min' h else a

theorem hook_mem {lab : V → V} {a : V} (h : (neighbors E lab a).Nonempty) :
    hook E lab a ∈ neighbors E lab a := by
  classical
  rw [hook, dif_pos h]
  exact Finset.min'_mem _ _

theorem hook_twice (sym : ∀ i j, E i j → E j i) (lab : V → V) (a : V) :
    hook E lab (hook E lab a) ≤ a := by
  classical
  by_cases h : (neighbors E lab a).Nonempty
  · obtain ⟨hne,i,j,hij,hi,hj⟩ := (mem_neighbors E).mp (hook_mem E h)
    have ha : a ∈ neighbors E lab (hook E lab a) :=
      (mem_neighbors E).mpr ⟨hne.symm,j,i,sym _ _ hij,hj,hi⟩
    exact (show hook E lab (hook E lab a) = (neighbors E lab (hook E lab a)).min' ⟨a,ha⟩ by
      rw [hook, dif_pos (show (neighbors E lab (hook E lab a)).Nonempty from ⟨a,ha⟩)]).le.trans
        (Finset.min'_le _ a ha)
  · have he : hook E lab a = a := by rw [hook, dif_neg h]
    rw [he, he]

noncomputable def step (lab : V → V) (i : V) := representative (hook E lab) (lab i)

/-- A current label is always a vertex in the same component. -/
def Sound (lab : V → V) := ∀ i, EqvGen E i (lab i)

theorem sound_step {lab : V → V} (hs : Sound E lab) : Sound E (step E lab) := by
  classical
  have hh : ∀ a, EqvGen E a (hook E lab a) := by
    intro a
    by_cases h : (neighbors E lab a).Nonempty
    · obtain ⟨_,i,j,hij,hi,hj⟩ := (mem_neighbors E).mp (hook_mem E h)
      have e := EqvGen.trans _ _ _ (EqvGen.symm _ _ (hs i))
        (EqvGen.trans _ _ _ (EqvGen.rel _ _ hij) (hs j))
      rwa [hi,hj] at e
    · rw [hook, dif_neg h]; exact .refl _
  intro i
  have hi : ∀ k : ℕ, EqvGen E i ((hook E lab)^[k] (lab i)) := by
    intro k
    induction k with
    | zero => exact hs i
    | succ k ih => rw [Function.iterate_succ_apply']; exact .trans _ _ _ ih (hh _)
  unfold step representative
  dsimp only
  rcases min_choice ((hook E lab)^[2^rounds V] (lab i)) (hook E lab ((hook E lab)^[2^rounds V] (lab i))) with he|he
  · rw [he]; exact hi _
  · rw [he]; exact .trans _ _ _ (hi _) (hh _)

private theorem boundary (sym : ∀ i j, E i j → E j i)
    {lab : V → V} {x y : V} (h : EqvGen E x y) (hne : lab x ≠ lab y) :
    (neighbors E lab (lab x)).Nonempty := by
  classical
  by_contra hn
  have local_step : ∀ i j, E i j → lab i = lab x → lab j = lab x := by
    intro i j hij hi
    by_contra hji
    exact hn ⟨lab j, (mem_neighbors E).mpr ⟨Ne.symm hji, i,j,hij,hi,rfl⟩⟩
  have transfer : ∀ a b, EqvGen E a b → (lab a = lab x ↔ lab b = lab x) := by
    intro a b hab
    induction hab with
    | rel i j e => exact ⟨local_step i j e, local_step j i (sym i j e)⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih hj => exact ih.trans hj
  exact hne ((transfer x y h).mp rfl).symm

def fiber (lab : V → V) (x : V) := Finset.univ.filter (fun y => lab y = lab x)

private theorem mem_fiber {lab : V → V} {x y : V} :
    y ∈ fiber lab x ↔ lab y = lab x := by simp [fiber]

noncomputable def labels (k : ℕ) := (step E)^[k] id

/-- After k rounds, a class which is still missing a connected vertex
contains at least 2^k vertices. -/
theorem unfinished (sym : ∀ i j, E i j → E j i) (k : ℕ) {x y : V}
    (h : EqvGen E x y) (hne : labels E k x ≠ labels E k y) :
    2^k ≤ (fiber (labels E k) x).card := by
  induction k generalizing x y with
  | zero => exact Finset.card_pos.mpr ⟨x, mem_fiber.mpr rfl⟩
  | succ k ih =>
    let l := labels E k
    have he : labels E (k+1) = step E l := Function.iterate_succ_apply' _ _ _
    rw [he] at hne ⊢
    have hold : l x ≠ l y := fun e => hne (congrArg (representative (hook E l)) e)
    obtain ⟨hn,i,j,hij,hi,hj⟩ := (mem_neighbors E).mp (hook_mem E (boundary E sym h hold))
    have hx : 2^k ≤ (fiber l x).card := ih h hold
    have hj' : 2^k ≤ (fiber l j).card :=
      ih (EqvGen.symm _ _ (EqvGen.rel _ _ hij)) (by change l j ≠ l i; rw [hi,hj]; exact hn.symm)
    have heq : step E l j = step E l x := by
      rw [step, step, hj, ← coalesce _ (hook_twice E sym l)]
    have hd : Disjoint (fiber l x) (fiber l j) := by
      refine Finset.disjoint_left.mpr fun z hz hz' => hn ?_
      exact (mem_fiber.mp hz).symm.trans ((mem_fiber.mp hz').trans hj)
    have hsub : fiber l x ∪ fiber l j ⊆ fiber (step E l) x := by
      intro z hz
      apply mem_fiber.mpr
      rcases Finset.mem_union.mp hz with hz|hz
      · exact congrArg (representative (hook E l)) (mem_fiber.mp hz)
      · exact (congrArg (representative (hook E l)) (mem_fiber.mp hz)).trans heq
    have hc := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hd] at hc
    rw [pow_succ, Nat.mul_two]
    exact (Nat.add_le_add hx hj').trans hc

/-- Final correctness for any finite undirected graph. -/
theorem concomps (sym : ∀ i j, E i j → E j i) (x y : V) :
    labels E (rounds V) x = labels E (rounds V) y ↔ EqvGen E x y := by
  constructor
  · intro h
    have hs : ∀ k, Sound E (labels E k) := by
      intro k
      induction k with
      | zero => exact fun _ => .refl _
      | succ k ih => rw [labels, Function.iterate_succ_apply']; exact sound_step E ih
    have hy := hs (rounds V) y
    rw [← h] at hy
    exact .trans _ _ _ (hs _ x) (.symm _ _ hy)
  · intro h
    by_contra hn
    have hsmall := Finset.card_lt_univ_of_notMem
      (show y ∉ fiber (labels E (rounds V)) x from fun hy => hn (mem_fiber.mp hy).symm)
    exact (not_lt_of_ge ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (unfinished E sym _ h hn))) hsmall

end Algorithmics.ParallelComponents
