import Mathlib.Data.List.Permutation

/-! # §§9.6–9.7 • Implicit search trees and safe pruning -/

namespace Brassard.ExploringGraphs

namespace Knapsack

/-- §9.6.1. Positive weights guarantee that a take step decreases capacity. -/
structure Item where
  weight : Nat
  value : Nat
  positive : 0 < weight

/-- A feasible ordered load may skip an item type, or take it and retain
the option of taking it again. Leftover capacity is allowed. -/
inductive Feasible : List Item → Nat → Nat → Prop
  | empty {c} : Feasible [] c 0
  | skip {a as c v} : Feasible as c v → Feasible (a :: as) c v
  | take {a : Item} {as c v} : a.weight ≤ c → Feasible (a :: as) (c-a.weight) v →
      Feasible (a :: as) c (a.value + v)

def backpack : Nat → List Item → Nat → Nat
  | 0, _, _ => 0
  | _+1, [], _ => 0
  | f+1, a :: as, c =>
    let skip := backpack f as c
    if a.weight ≤ c then max skip (a.value + backpack f (a :: as) (c-a.weight)) else skip

theorem optimum (f : Nat) (items : List Item) (c : Nat) (fuel : items.length + c ≤ f) :
    Feasible items c (backpack f items c) ∧
    ∀ v, Feasible items c v → v ≤ backpack f items c := by
  induction f generalizing items c with
  | zero =>
    cases items with
    | nil => exact ⟨.empty,fun v h => by cases h; exact Nat.le_refl _⟩
    | cons => simp at fuel
  | succ f ih =>
    cases items with
    | nil => exact ⟨.empty,fun v h => by cases h; exact Nat.le_refl _⟩
    | cons a as =>
      rw [List.length_cons] at fuel
      obtain ⟨s,us⟩ := ih as c (by omega)
      rw [backpack]
      split
      next h =>
        have pos := a.positive
        obtain ⟨t,ut⟩ := ih (a :: as) (c-a.weight) (by rw [List.length_cons]; omega)
        constructor
        · rcases Nat.le_total (backpack f as c)
            (a.value + backpack f (a :: as) (c-a.weight)) with l | l
          · rw [Nat.max_eq_right l]
            exact .take h t
          · rw [Nat.max_eq_left l]
            exact .skip s
        · intro v hv
          cases hv with
          | skip p => exact Nat.le_trans (us _ p) (Nat.le_max_left _ _)
          | take _ p => exact Nat.le_trans (Nat.add_le_add_left (ut _ p) _) (Nat.le_max_right _ _)
      next h =>
        refine ⟨.skip s, fun v hv => ?_⟩
        cases hv with
        | skip p => exact us _ p
        | take => contradiction

/-- §9.7.2. If every remaining item has density at most p/q, no completion
can add more than c*p/q value. The inequality is stated without division. -/
theorem density_bound {xs : List Item} {c v : Nat} (h : Feasible xs c v)
    (p q : Nat) (rat : ∀ a ∈ xs, a.value * q ≤ a.weight * p) :
    v * q ≤ c * p := by
  induction h with
  | empty => simp
  | skip _ ih => exact ih (fun a ha => rat _ (List.mem_cons_of_mem _ ha))
  | @take a as c v le _ ih =>
    have u := rat a List.mem_cons_self
    have w := Nat.add_le_add u (ih rat)
    rw [← Nat.add_mul _ _ p, Nat.add_sub_of_le le] at w
    rw [Nat.add_mul]
    exact w

def fig912 : List Item :=
  [⟨2,3,by decide⟩,⟨3,5,by decide⟩,⟨4,6,by decide⟩,⟨5,10,by decide⟩]

theorem fig912_optimal : Feasible fig912 8 15 ∧ ∀ v, Feasible fig912 8 v → v ≤ 15 := by
  have h := optimum 12 fig912 8 (by decide)
  rwa [show backpack 12 fig912 8 = 15 by decide] at h

end Knapsack

namespace Backtracking

variable {α : Type}

/-- §§9.6.2–9.6.3. Extend a promising vector by one coordinate.
Store the newest coordinate first. -/
def extend (choices : List α) (ok : α → List α → Bool) : Nat → List (List α)
  | 0 => [[]]
  | k+1 => (extend choices ok k).flatMap (fun xs =>
      (choices.filter (fun x => ok x xs)).map (fun x => x :: xs))

def Legal (choices : List α) (ok : α → List α → Bool) : List α → Prop
  | [] => True
  | x :: xs => x ∈ choices ∧ ok x xs = true ∧ Legal choices ok xs

theorem complete (choices : List α) (ok : α → List α → Bool) (k : Nat) (ys : List α) :
    ys ∈ extend choices ok k ↔ ys.length = k ∧ Legal choices ok ys := by
  induction k generalizing ys with
  | zero => cases ys <;> simp [extend,Legal]
  | succ k ih =>
    rw [extend]
    constructor
    · intro h
      obtain ⟨xs, m, hy⟩ := List.mem_flatMap.mp h
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      obtain ⟨c, o⟩ := List.mem_filter.mp hx
      obtain ⟨l, p⟩ := (ih xs).mp m
      exact ⟨by simp [l], c, o, p⟩
    · cases ys with
      | nil => simp
      | cons x xs =>
        simp only [List.length_cons,Nat.succ.injEq,Legal]
        rintro ⟨l,c,o,p⟩
        exact List.mem_flatMap.mpr ⟨xs,(ih xs).mpr ⟨l,p⟩,
          List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨c,o⟩,rfl⟩⟩

/-- Separation d rows apart requires distinct columns and both diagonals. -/
def safe (x : Nat) : Nat → List Nat → Bool
  | _, [] => true
  | d, y :: ys => decide (x ≠ y ∧ x+d ≠ y ∧ y+d ≠ x) && safe x (d+1) ys

def Safe (x : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | d, y :: ys => x ≠ y ∧ x+d ≠ y ∧ y+d ≠ x ∧ Safe x (d+1) ys

theorem safe_spec (x d : Nat) (ys : List Nat) : safe x d ys = true ↔ Safe x d ys := by
  induction ys generalizing d with
  | nil => simp [safe, Safe]
  | cons y ys ih => simp [safe, Safe, ih, and_assoc]

def Board (n : Nat) : List Nat → Prop
  | [] => True
  | x :: xs => x < n ∧ Safe x 1 xs ∧ Board n xs

def queens (n : Nat) := extend (List.range n) (fun x => safe x 1) n

theorem queens_correct (n : Nat) (ys : List Nat) :
    ys ∈ queens n ↔ ys.length = n ∧ Board n ys := by
  rw [queens,complete]
  apply and_congr_right'
  induction ys with
  | nil => simp [Board,Legal]
  | cons x xs ih => simp [Board, Legal, safe_spec,ih]

example : (queens 4).length = 2 := by decide
example : Board 8 [0,4,7,5,2,6,1,3] := by
  simp [Board,Safe]

end Backtracking

namespace BranchBound

/-- §9.7. Bounds at internal nodes may underestimate arbitrarily.
The traversal keeps a feasible incumbent and processes the left branch first. -/
inductive Tree where
  | leaf (cost : Nat)
  | fork (lower : Nat) (left right : Tree)

open Tree

def costs : Tree → List Nat
  | leaf n => [n]
  | fork _ l r => costs l ++ costs r

def Valid : Tree → Prop
  | leaf _ => True
  | fork b l r => Valid l ∧ Valid r ∧ ∀ k ∈ costs l ++ costs r, b ≤ k

def solve : Tree → Nat → Nat
  | leaf n, best => min best n
  | fork b l r, best => if best ≤ b then best else solve r (solve l best)

theorem solve_spec (t : Tree) (h : Valid t) (best : Nat) :
    solve t best ∈ best :: costs t ∧ ∀ k ∈ best :: costs t, solve t best ≤ k := by
  induction t generalizing best with
  | leaf n =>
    simp [solve,costs]
    omega
  | fork b l r il ir =>
    rw [solve, costs]
    split
    next e =>
      refine ⟨List.mem_cons_self, fun k hk => ?_⟩
      rcases List.mem_cons.mp hk with rfl | m
      · exact Nat.le_refl _
      · exact Nat.le_trans e (h.2.2 k m)
    next =>
      obtain ⟨ml,ul⟩ := il h.1 best
      obtain ⟨mr,ur⟩ := ir h.2.1 (solve l best)
      constructor
      · rcases List.mem_cons.mp mr with e | m
        · rw [e]
          exact List.mem_cons.mpr ((List.mem_cons.mp ml).imp_right (List.mem_append_left _))
        · exact List.mem_cons_of_mem _ (List.mem_append_right _ m)
      · intro k hk
        have le := ur _ List.mem_cons_self
        rcases List.mem_cons.mp hk with rfl | m
        · exact Nat.le_trans le (ul _ List.mem_cons_self)
        rcases List.mem_append.mp m with u | u
        · exact Nat.le_trans le (ul _ (List.mem_cons_of_mem _ u))
        · exact ur _ (List.mem_cons_of_mem _ u)

/-- Figure 9.13. Agent rows are fixed, tasks numbered 1 to 4. -/
def assignment : List Nat → Nat
  | [a,b,c,d] =>
    [0,11,12,18,40][a]! + [0,14,15,13,22][b]! +
      [0,11,17,19,23][c]! + [0,17,14,20,28][d]!
  | _ => 0

/-- Independent check over all 24 assignments, including the branch
starting with a ↦ 4 that can be discarded using the initial incumbent 73. -/
theorem assignment_optimal : assignment [1,3,4,2] = 61 ∧
    ∀ xs, xs.Perm [1,2,3,4] → 61 ≤ assignment xs ∧
      (xs.head? = some 4 → 78 ≤ assignment xs) := by
  have cert : [1,2,3,4].permutations'.all (fun xs =>
      decide (61 ≤ assignment xs ∧ (xs.head? = some 4 → 78 ≤ assignment xs))) = true := by decide
  exact ⟨by decide, fun xs h => of_decide_eq_true
    (List.all_eq_true.mp cert xs (List.mem_permutations'.mpr h))⟩

end BranchBound

end Brassard.ExploringGraphs
