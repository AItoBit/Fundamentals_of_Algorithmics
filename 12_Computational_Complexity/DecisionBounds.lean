import Asymptotic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.Prod

/-! # Chapter 12, §§12.1–12.3. Information and adversaries

Trees count terminal verdicts. For comparisons and connectivity we work with the
transcript of a deterministic algorithm, quantified over all consistent inputs.
-/
namespace Algorithmics.Complexity

inductive Tree where
  | leaf
  | unary (child : Tree)
  | fork (left right : Tree)
deriving Repr

namespace Tree
def leaves : Tree → ℕ
  | leaf => 1
  | unary t => t.leaves
  | fork s t => s.leaves + t.leaves

def height : Tree → ℕ
  | leaf => 0
  | unary t => t.height + 1
  | fork s t => max s.height t.height + 1

def external : Tree → ℕ
  | leaf => 0
  | unary t => t.external + t.leaves
  | fork s t => s.external + t.external + s.leaves + t.leaves

theorem positive (t : Tree) : 0 < t.leaves := by
  induction t <;> simp only [leaves] <;> omega

-- §12.1 and Problem 12.1.
theorem capacity (t : Tree) : t.leaves ≤ 2^t.height := by
  induction t with
  | leaf => decide
  | unary t ih => rw [height,leaves,pow_succ]; omega
  | fork s t hs ht =>
    rw [height,leaves,pow_succ]
    have h₁ := hs.trans (Nat.pow_le_pow_right (by decide) (le_max_left s.height t.height))
    have h₂ := ht.trans (Nat.pow_le_pow_right (by decide) (le_max_right s.height t.height))
    omega

theorem twenty_questions (t : Tree) (h : 1000000 ≤ t.leaves) : 20 ≤ t.height := by
  by_contra! hh
  have p := t.capacity.trans (Nat.pow_le_pow_right (by decide) (show t.height ≤ 19 by omega))
  omega

-- The two children pay for one extra question. The tangent line for ln gives
-- the entropy bound directly, including unbalanced splits.
private theorem log_share (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    x*(Real.log (x+y)-Real.log 2-Real.log x) ≤ (x+y)/2-x := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (x+y)/(2*x) by positivity)
  rw [Real.log_div (by positivity) (by positivity),Real.log_mul (by norm_num) hx.ne',
    ← sub_sub] at h
  calc
    _ ≤ x*((x+y)/(2*x)-1) := mul_le_mul_of_nonneg_left h hx.le
    _ = _ := by field_simp

private theorem split_bound (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    (x+y)*Real.log (x+y) ≤ x*Real.log x + y*Real.log y + (x+y)*Real.log 2 := by
  have h := log_share y x hy hx
  rw [add_comm y x] at h
  linarith [log_share x y hx hy]

theorem external_lower (t : Tree) :
    (t.leaves:ℝ)*Real.log t.leaves ≤ t.external * Real.log 2 := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ)<2)
  induction t with
  | leaf => simp [leaves, external]
  | unary t ih =>
    rw [leaves,external,Nat.cast_add]
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) t.leaves) h₂.le]
  | fork s t hs ht =>
    have hp : (0:ℝ) < s.leaves := by exact_mod_cast s.positive
    have hq : (0:ℝ) < t.leaves := by exact_mod_cast t.positive
    rw [leaves,external]
    push_cast
    linarith [split_bound _ _ hp hq]

-- Theorem 12.2.1: average depth is at least log₂ of the number of leaves.
theorem average_height (t : Tree) :
    Real.logb 2 t.leaves ≤ (t.external:ℝ) / t.leaves := by
  have hp : (0:ℝ) < t.leaves := by exact_mod_cast t.positive
  rw [Real.logb,div_le_div_iff₀ (Real.log_pos (by norm_num)) hp,mul_comm]
  exact t.external_lower

-- §12.2.1. A distinct verdict per ordering requires n! leaves.
theorem comparison_sort (n : ℕ) (t : Tree) (h : n.factorial ≤ t.leaves) :
    n.factorial ≤ 2^t.height ∧ Real.logb 2 n.factorial ≤ (t.external:ℝ) / t.leaves := by
  have hp : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  exact ⟨h.trans t.capacity,(Real.logb_le_logb_of_le (by norm_num) hp
    (by exact_mod_cast h)).trans t.average_height⟩

end Tree

-- Problem 3.24 and §12.2.1. No use of Stirling's formula.
theorem log_factorial_bounds (n : ℕ) (hn : 1 ≤ n) :
    Real.log n.factorial ≤ n*Real.log n ∧ n*Real.log n ≤ 4*Real.log n.factorial := by
  have hf : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · have h := Real.log_le_log hf (show (n.factorial:ℝ) ≤ (n:ℝ)^n by
      exact_mod_cast Nat.factorial_le_pow n)
    rwa [Real.log_pow] at h
  · let m := n / 2
    let k := n-m
    have hmk : m+k = n := by unfold k m; omega
    have hk : n ≤ 2*k := by unfold k m; omega
    have hs : n ≤ (m+1)^2 := by
      have hh' : n ≤ 2*m+1 := by unfold m; omega
      nlinarith
    have hlow : (m+1)^k ≤ n.factorial := by
      rw [← hmk]
      exact (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
        Nat.factorial_mul_pow_le_factorial
    have hl := Real.log_le_log (show (0:ℝ) < ((m:ℝ)+1)^k by positivity)
      (show ((m:ℝ)+1)^k ≤ n.factorial by exact_mod_cast hlow)
    have hu := Real.log_le_log (show (0:ℝ) < n by linarith)
      (show (n:ℝ) ≤ ((m:ℝ)+1)^2 by exact_mod_cast hs)
    rw [Real.log_pow] at hl hu
    have hkk : (n:ℝ) ≤ 2*k := by exact_mod_cast hk
    have h := mul_le_mul hkk hu (Real.log_nonneg hh) (by positivity)
    norm_num at h
    linarith

theorem log_factorial : Growth.Theta (fun n => Real.log n.factorial)
    (fun n => (n:ℝ)*Real.log n) :=
  ⟨⟨1,one_pos,1,fun n hn => by simpa using (log_factorial_bounds n hn).1⟩,
    4,by norm_num,1,fun n hn => (log_factorial_bounds n hn).2⟩

-- §12.2.2. A weighing outcome has three possible values. Encoding every
-- possible verdict by its padded outcome string gives this necessary condition.
theorem weighing_capacity {n k : ℕ} (code : Fin n → (Fin k → Fin 3))
    (inj : Function.Injective code) : n ≤ 3^k := by
  simpa using Fintype.card_le_of_injective code inj

-- §12.3.1. Order each pair as (loser,winner) using the strictly increasing
-- reference input. The output must dominate every consistent alternative.
theorem maximum_lower {n : ℕ} (trace : List (Fin n × Fin n)) (answer : Fin n)
    (responses : ∀ p ∈ trace, p.1.val < p.2.val)
    (correct : ∀ x : Fin n → ℕ, (∀ p ∈ trace, x p.1 < x p.2) →
      ∀ i, x i ≤ x answer) : n ≤ trace.length+1 := by
  let losers := (trace.map Prod.fst).toFinset
  have cover : Finset.univ ⊆ insert answer losers := by
    intro i _
    by_contra h
    have hn : i ≠ answer := fun e => h (by simp [e])
    have hl : ∀ p ∈ trace, p.1 ≠ i := by
      intro p hp e
      apply h
      exact Finset.mem_insert_of_mem (by
        unfold losers; rw [List.mem_toFinset,List.mem_map]; exact ⟨p,hp,e⟩)
    let x := fun j : Fin n => if j = i then n else j.val
    have agree : ∀ p ∈ trace, x p.1 < x p.2 := by
      intro p hp
      dsimp [x]
      rw [if_neg (hl p hp)]
      split
      · exact p.1.isLt
      · exact responses p hp
    have bad := correct x agree i
    simp [x,hn.symm] at bad
    exact (Nat.not_le_of_lt answer.isLt) bad
  have size := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  have hc : losers.card ≤ trace.length := by simpa using (trace.map Prod.fst).toFinset_card_le
  simp at size; omega

-- §12.3.2. Two disjoint cliques; a bridge is the only bit distinguishing
-- a disconnected instance from a connected instance.
inductive Reach {V : Type} (edge : V → V → Prop) : V → V → Prop
  | refl (x) : Reach edge x x
  | step {x y z} : Reach edge x y → edge y z → Reach edge x z

def Connected {V : Type} (edge : V → V → Prop) := ∀ x y, Reach edge x y

variable {l r : ℕ}
def cliqueGraph (cross : Fin l → Fin r → Prop) :
    (Fin l ⊕ Fin r) → (Fin l ⊕ Fin r) → Prop
  | .inl _, .inl _ | .inr _, .inr _ => True
  | .inl i, .inr j | .inr j, .inl i => cross i j

theorem bridge_connects {cross : Fin l → Fin r → Prop} {i j} (h : cross i j) :
    Connected (cliqueGraph cross) := by
  intro x y
  cases x with
  | inl a =>
    cases y with
    | inl b => exact .step (.refl _) trivial
    | inr b => exact .step (.step (.step (.refl _) (y := Sum.inl a) (z := Sum.inl i)
        trivial) (z := Sum.inr j) h) trivial
  | inr a =>
    cases y with
    | inr b => exact .step (.refl _) trivial
    | inl b => exact .step (.step (.step (.refl _) (y := Sum.inr a) (z := Sum.inr j)
        trivial) (z := Sum.inl i) h) trivial

theorem no_bridge (i : Fin l) (j : Fin r) :
    ¬Connected (cliqueGraph (fun _ : Fin l => fun _ : Fin r => False)) := by
  intro h
  have onlyLeft : ∀ y, Reach (cliqueGraph (fun _ : Fin l => fun _ : Fin r => False))
      (.inl i) y → ∃ k, y = Sum.inl k := by
    intro y p
    induction p with
    | refl => exact ⟨i,rfl⟩
    | @step y z _ edge ih =>
      obtain ⟨k,rfl⟩ := ih
      cases z with
      | inl a => exact ⟨a,rfl⟩
      | inr a => exact False.elim edge
  obtain ⟨k,hk⟩ := onlyLeft _ (h (.inl i) (.inr j))
  cases hk

theorem connectivity_lower (queries : List (Fin l × Fin r))
    (determines : ∀ cross : Fin l → Fin r → Prop,
      (∀ p ∈ queries, ¬cross p.1 p.2) →
      (Connected (cliqueGraph cross) ↔
       Connected (cliqueGraph (fun _ : Fin l => fun _ : Fin r => False)))) :
    l*r ≤ queries.length := by
  have cover : Finset.univ ⊆ queries.toFinset := by
    rintro ⟨i,j⟩ _
    rw [List.mem_toFinset]
    by_contra h
    let cross := fun x y => x = i ∧ y = j
    have same := determines cross (by
      rintro ⟨x,y⟩ hp ⟨rfl,rfl⟩; exact h hp)
    exact no_bridge i j (same.mp (bridge_connects (cross := cross) ⟨rfl,rfl⟩))
  simpa using (Finset.card_le_card cover).trans queries.toFinset_card_le

-- §12.3.3. Counting phase of the odd-size median adversary: the first phase
-- initializes pairs, and only the remaining comparisons can create losers.
theorem median_count {n init later : ℕ} (hi : 2*init+1 = n)
    (lost : List (Fin n)) (budget : lost.length ≤ later) (answer : Fin n)
    (cover : ∀ i, i ≠ answer → i ∈ lost) : 3*(n-1) ≤ 2*(init+later) := by
  have h : Finset.univ ⊆ insert answer lost.toFinset := by
    intro i _
    by_cases e : i = answer
    · simp [e]
    · simp [cover i e]
  have h₁ := (Finset.card_le_card h).trans (Finset.card_insert_le _ _)
  simp at h₁
  have := lost.toFinset_card_le
  omega

end Algorithmics.Complexity
