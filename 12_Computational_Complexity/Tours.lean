-- Adapted from AItoBit/algorithm-desing-kleinberg, 08_NP_and_Computational_Intractability/Tours.lean
-- (Apache-2.0, revision 28b6b7b1). See the chapter guide for changes.
import Mathlib.Tactic

/-! # Theorem 12.5.9. Hamiltonian cycle to TSP decision

The reduction preserves yes and no instances. The chosen vertex v anchors
the directed cycle, and the empty tail still requires a loop at v.
-/
namespace Fundamentals.Reductions.Tours
open List
variable {V : Type} (G : V → V → Prop) (v : V)

def Once (xs : List V) := xs.Nodup ∧ ∀ x, x ∈ xs
def Cycle := ∃ xs : List V, Once (v :: xs) ∧ (v :: (xs ++ [v])).IsChain G

section Tsp
variable [DecidableRel G]

def price (x y : V) := if G x y then 1 else 2

def cost (v : V) : V → List V → ℕ
  | x, [] => price G x v
  | x, y :: ys => price G x y + cost v y ys

theorem cost_bound (u : V) (xs : List V) :
    xs.length + 1 ≤ cost G v u xs ∧
    (cost G v u xs ≤ xs.length + 1 ↔ (u :: (xs ++ [v])).IsChain G) := by
  induction xs generalizing u with
  | nil => by_cases h : G u v <;> simp [cost,price,h]
  | cons x xs ih =>
    obtain ⟨hl,he⟩ := ih x
    simp only [cost,price,List.length_cons,cons_append,isChain_cons_cons]
    rw [← he]
    by_cases h : G u x
    · rw [if_pos h, and_iff_right h]
      omega
    · rw [if_neg h]
      constructor
      · omega
      · exact ⟨fun hle => by omega,fun heq => (h heq.1).elim⟩

/-- Every arc costs one or two. The threshold is the number of cities. -/
theorem salesman [Fintype V] :
    Cycle G v ↔ ∃ xs, Once (v :: xs) ∧ cost G v v xs ≤ Fintype.card V := by
  classical
  unfold Cycle
  refine exists_congr fun xs => and_congr_right fun h => ?_
  have eq : xs.length + 1 = Fintype.card V := by
    have hu : (v :: xs).toFinset = Finset.univ := Finset.eq_univ_of_forall (by simpa using h.2)
    simpa [hu] using (List.toFinset_card_of_nodup h.1).symm
  rw [← eq,(cost_bound G v v xs).2]
end Tsp

/-- Writing a full cost matrix needs one entry per ordered pair. -/
theorem entries [Fintype V] :
    Fintype.card (V × V) = (Fintype.card V)^2 := by simp [sq]

end Fundamentals.Reductions.Tours
