import Mathlib.Data.ENat.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log

/-! # §11.4.1 Parallel all-pairs shortest paths
Edge weights are extended naturals, with ⊤ for a missing arc. Each round
uses the previous distance matrix throughout. Removing repeated vertices
does not increase cost, so a logarithmic number of rounds suffices.
-/

namespace Algorithmics.ParallelPaths

variable {V : Type*}

abbrev Matrix (V : Type*) := V → V → ℕ∞

/-- A walk is encoded by its starting vertex and the list of vertices
visited after it, so the length of the list counts arcs. -/
def finish (x : V) : List V → V
  | [] => x
  | y :: ys => finish y ys

def cost (w : Matrix V) (x : V) : List V → ℕ∞
  | [] => 0
  | y :: ys => w x y + cost w y ys

theorem join (w : Matrix V) (x : V) (p q : List V) :
    finish x (p ++ q) = finish (finish x p) q ∧
    cost w x (p ++ q) = cost w x p + cost w (finish x p) q := by
  induction p generalizing x with
  | nil => simp [cost, finish]
  | cons y ys ih => simp [cost, finish, ih y, add_assoc]

/-- Delete an initial segment ending at the starting vertex. -/
private theorem remove_loop (w : Matrix V) (x : V) (p q : List V) :
    finish x (p ++ x :: q) = finish x q ∧ cost w x q ≤ cost w x (p ++ x :: q) := by
  rw [(join w x p _).1, (join w x p _).2, finish, cost]
  exact ⟨rfl, le_add_self.trans le_add_self⟩

theorem simple_walk (w : Matrix V) (x : V) (p : List V) :
    ∃ q, (x :: q).Nodup ∧ finish x q = finish x p ∧ cost w x q ≤ cost w x p := by
  induction p generalizing x with
  | nil => exact ⟨[], by simp, rfl, le_rfl⟩
  | cons y ys ih =>
    obtain ⟨q, hq, hf, hc⟩ := ih y
    have hc' : cost w x (y :: q) ≤ cost w x (y :: ys) := add_le_add_left hc _
    have hf' : finish x (y :: q) = finish x (y :: ys) := hf
    by_cases h : x ∈ y :: q
    · obtain ⟨r, s, h⟩ := List.mem_iff_append.mp h
      rw [h] at hq hc' hf'
      obtain ⟨h₁, h₂⟩ := remove_loop w x r s
      exact ⟨s, (List.nodup_append.mp hq).2.1, h₁.symm.trans hf', h₂.trans hc'⟩
    · exact ⟨y :: q, List.nodup_cons.mpr ⟨h, hq⟩, hf', hc'⟩

/-- A bounded distance is attained and is minimal among all walks
with at most k arcs. -/
def Best (w D : Matrix V) (k : ℕ) :=
  ∀ x y, (∃ p : List V, p.length ≤ k ∧ finish x p = y ∧ D x y = cost w x p) ∧
    ∀ p : List V, p.length ≤ k → finish x p = y → D x y ≤ cost w x p

theorem initial (w : Matrix V) (hw : ∀ i, w i i = 0) : Best w w 1 := by
  intro x y
  constructor
  · exact ⟨[y], le_rfl, rfl, by simp [cost]⟩
  · rintro (_|⟨z, _|⟨t, ts⟩⟩) hp he
    · change x = y at he
      subst y; rw [hw]; exact le_rfl
    · change z = y at he
      subst z; simp [cost]
    · simp at hp

variable [Fintype V]

/-- The diagonal is zero, so choosing the starting vertex as midpoint
also includes the previous best distance as a candidate. -/
noncomputable def square (D : Matrix V) : Matrix V :=
  fun i j => Finset.univ.inf (fun m => D i m + D m j)

theorem doubled {w D : Matrix V} {k : ℕ} (h : Best w D k) : Best w (square D) (k+k) := by
  intro x y
  constructor
  · obtain ⟨m, _, hm⟩ := Finset.univ.exists_mem_eq_inf
      ⟨x, Finset.mem_univ _⟩ (fun m => D x m + D m y)
    obtain ⟨p, hp, hx, hc⟩ := (h x m).1
    obtain ⟨q, hq, hy, hd⟩ := (h m y).1
    refine ⟨p ++ q, by rw [List.length_append]; omega, ?_, ?_⟩
    · rw [(join w x p q).1, hx, hy]
    · rw [square, hm, hc, hd, (join w x p q).2, hx]
  · intro p hp he
    let m := finish x (p.take k)
    have h₁ := (h x m).2 (p.take k) (by simp) rfl
    have h₂ := (h m y).2 (p.drop k) (by rw [List.length_drop]; omega)
      (by dsimp [m]; rw [← (join w x _ _).1, List.take_append_drop, he])
    have h₃ : square D x y ≤ D x m + D m y :=
      Finset.inf_le (f := fun z => D x z + D z y) (Finset.mem_univ m)
    refine h₃.trans ((add_le_add h₁ h₂).trans ?_)
    dsimp [m]
    rw [← (join w _ _ _).2, List.take_append_drop]

theorem round_invariant (w : Matrix V) (hw : ∀ i, w i i = 0) (k : ℕ) :
    Best w (square^[k] w) (2^k) := by
  induction k with
  | zero => exact initial w hw
  | succ k ih => rw [Function.iterate_succ_apply', pow_succ, Nat.mul_two]; exact doubled ih

/-- Every returned distance has a witness and bounds the cost of every
walk, with no restriction on the length of a competing walk. -/
theorem parpaths (w : Matrix V) (hw : ∀ i, w i i = 0) (x y : V) :
    let D := square^[Nat.clog 2 (Fintype.card V)] w
    (∃ p, finish x p = y ∧ D x y = cost w x p) ∧
    ∀ p, finish x p = y → D x y ≤ cost w x p := by
  intro D
  obtain ⟨⟨q, _, he, hc⟩, h⟩ := round_invariant w hw (Nat.clog 2 (Fintype.card V)) x y
  refine ⟨⟨q, he, hc⟩, ?_⟩
  intro p hp
  obtain ⟨r, hr, h₁, h₂⟩ := simple_walk w x p
  have hn := hr.length_le_card
  rw [List.length_cons] at hn
  have hk := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card V)
  exact (h r (by omega) (h₁.trans hp)).trans h₂

end Algorithmics.ParallelPaths
