import Mathlib.Tactic

/-! # §6.6.1. Total time in the system

A job in position i contributes its duration to its own completion time
and to that of every later job. We prove both extremal orders with the
same adjacent-exchange argument. -/
namespace Fundamentals.Service

def total : List ℤ → ℤ
  | [] => 0
  | x :: xs => x * (xs.length + 1 : ℤ) + total xs

def completions (t : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: xs => (t+x) :: completions (t+x) xs

theorem completion_sum (l : List ℤ) (t : ℤ) :
    (completions t l).sum = t * l.length + total l := by
  induction l generalizing t with
  | nil => simp [completions, total]
  | cons x xs ih =>
    simp [completions, total, ih]
    ring

theorem front (a : ℤ) (l r : List ℤ) (small : ∀ b ∈ l, a ≤ b) :
    total (a :: (l ++ r)) ≤ total (l ++ a :: r) := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih =>
    have h := ih (fun x hx => small x (List.mem_cons_of_mem _ hx))
    have ab := small b List.mem_cons_self
    simp only [List.cons_append, total, List.length_append, List.length_cons,
      Int.natCast_add, Int.natCast_one] at h ⊢
    linarith

/-- Theorem 6.6.1. Shortest first minimizes the sum over all permutations. -/
theorem shortest_first {l r : List ℤ} (sorted : l.Pairwise (· ≤ ·)) (perm : l.Perm r) :
    total l ≤ total r := by
  induction l generalizing r with
  | nil => rw [List.nil_perm.mp perm]
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨u,v,rfl⟩ := List.append_of_mem (perm.mem_iff.mp List.mem_cons_self)
    have h : xs.Perm (u++v) := List.Perm.cons_inv (perm.trans List.perm_middle)
    have step := ih tail h
    refine le_trans ?_ (front x u v (fun b hb => le b (h.mem_iff.mpr (List.mem_append_left _ hb))))
    rw [total, total, h.length_eq]
    exact add_le_add_left step _

theorem negative (l : List ℤ) : total (l.map Neg.neg) = - total l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih =>
    simp [total, ih]
    ring

/-- Problem 6.19. Longest first gives a worst schedule. -/
theorem longest_first {l r : List ℤ} (sorted : l.Pairwise (· ≥ ·)) (perm : l.Perm r) :
    total r ≤ total l := by
  have hs : (l.map Neg.neg).Pairwise (· ≤ ·) := by simpa [List.pairwise_map] using sorted
  have h := shortest_first hs (perm.map Neg.neg)
  rwa [negative, negative, neg_le_neg_iff] at h

end Fundamentals.Service
