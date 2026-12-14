import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # §§11.1, 11.7.3–4, 11.8 and 11.9
Read/write restrictions, the stage and processor bounds for pipelined
parallel merging, and a distributed search with a collector.
-/

namespace Algorithmics.Distributed

/-- An access pattern for one synchronized round. -/
structure Access (P A X : Type*) where
  read : P → A → Prop
  write : P → A → X → Prop

namespace Access

variable {P A X : Type*} (s : Access P A X)

/-- Disallow a read and a write at the same address during a round. -/
def separated := ∀ p q a x, s.read p a → s.write q a x → False

def exclusiveWrites := ∀ p q a x y, s.write p a x → s.write q a y → p = q

def exclusiveReads := ∀ p q a, s.read p a → s.read q a → p = q

def CREW := s.separated ∧ s.exclusiveWrites

def EREW := s.CREW ∧ s.exclusiveReads

/-- Common-write variant of CRCW. -/
def CRCW := s.separated ∧ ∀ p q a x y, s.write p a x → s.write q a y → x = y

theorem erew_crew (h : s.EREW) : s.CREW := h.1

theorem crew_crcw (h : s.CREW) (localValue : ∀ p a x y, s.write p a x → s.write p a y → x = y) :
    s.CRCW := by
  refine ⟨h.1, ?_⟩
  intro p q a x y hx hy
  obtain rfl := h.2 p q a x y hx hy
  exact localValue p a x y hx hy

/-- A broadcast read is CREW-valid but violates exclusive reads. -/
theorem broadcast : ∃ s : Access Bool Unit Bool, s.CREW ∧ ¬ s.EREW := by
  let s : Access Bool Unit Bool := ⟨fun _ _ => True, fun _ _ _ => False⟩
  refine ⟨s, ⟨fun _ _ _ _ _ hw => hw.elim, fun _ _ _ _ _ hw _ => hw.elim⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h.2 false true () trivial trivial)

/-- The writes of a common losing flag may coincide on a CRCW machine. -/
theorem common_flag : ∃ s : Access Bool Unit Bool, s.CRCW ∧ ¬ s.CREW := by
  let s : Access Bool Unit Bool := ⟨fun _ _ => False, fun _ _ x => x = false⟩
  refine ⟨s, ⟨fun _ _ _ _ hr _ => hr.elim, fun _ _ _ _ _ hx hy => hx.trans hy.symm⟩, ?_⟩
  exact fun h => Bool.false_ne_true (h.2 false true () false false rfl rfl)

end Access

/-- §§11.7.3–4. The first internal level needs one stage and each
additional level needs three. The tree has 2^(k+1) leaves. -/
theorem pipeline (stages : ℕ → ℕ) (h₁ : stages 1 = 1)
    (step : ∀ k ≥ 1, stages (k+1) = stages k + 3) (k : ℕ) :
    stages (k+1) + 2 = 3*(k+1) := by
  induction k with
  | zero => simp [h₁]
  | succ k ih => rw [step (k+1) (by omega)]; omega

/-- The active arrays on successive levels shrink by at least a factor
of two. Their combined storage is at most twice the bottom level. -/
theorem active_storage (load : ℕ → ℕ) (h : ∀ k, 2 * load (k+1) ≤ load k) (m : ℕ) :
    (∑ i ∈ Finset.range m, load i) + 2 * load m ≤ 2 * load 0 := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ]; have := h m; omega

variable {P X : Type*} [DecidableEq X]

/-- §11.9. Candidate sets are assigned to workers. The master collects
all successful candidates, ignoring duplicates and order of arrival. -/
def collect (workers : Finset P) (batch : P → Finset X) (good : X → Prop) [DecidablePred good] :=
  workers.biUnion (fun p => (batch p).filter good)

theorem collected (workers : Finset P) (batch : P → Finset X)
    (good : X → Prop) [DecidablePred good] :
    collect workers batch good = (workers.biUnion batch).filter good := by
  ext x
  simp [collect, and_assoc, ← exists_and_right]

/-- Completeness and soundness whenever the assignments cover exactly
the candidate pool. No assumptions on the order or speed of workers. -/
theorem distributed_search (workers : Finset P) (batch : P → Finset X)
    (pool : Finset X) (h : workers.biUnion batch = pool) (good : X → Prop)
    [DecidablePred good] (x : X) :
    x ∈ collect workers batch good ↔ x ∈ pool ∧ good x := by
  rw [collected, h, Finset.mem_filter]

end Algorithmics.Distributed
