import Mathlib.Data.Nat.Log
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring

/-! # §§11.1, 11.3, 11.8. Synchronous processors and work

Each parallel round reads a common snapshot, computes one value per
virtual processor, then commits the results at the barrier. A batch on
q physical processors computes at most q of those values.
-/

namespace Algorithmics.ParallelWork

def work (p t : ℕ) := p*t

/-- Ceiling of p/q for positive p,q. -/
def batches (p q : ℕ) := (p-1)/q + 1

variable {p q : ℕ}

/-- Problem 11.7, including the divisibility case of the lower bound. -/
theorem capacity (hq : 0 < q) (hle : q ≤ p) :
    p ≤ q * batches p q ∧ q * batches p q < 2*p := by
  have hm := Nat.mod_lt (p-1) hq
  have hd := Nat.div_add_mod (p-1) q
  rw [batches, Nat.mul_add, Nat.mul_one]
  omega

/-- The round and processor assigned to a virtual job. -/
def address (hq : 0 < q) (hle : q ≤ p) (i : Fin p) : Fin (batches p q) × Fin q :=
  (⟨i.val / q, (Nat.div_lt_iff_lt_mul hq).mpr
    (i.isLt.trans_le (by rw [Nat.mul_comm]; exact (capacity hq hle).1))⟩,
    ⟨i.val % q, Nat.mod_lt _ hq⟩)

def job (z : Fin (batches p q) × Fin q) := q*z.1.val + z.2.val

theorem job_address (hq : 0 < q) (hle : q ≤ p) (i : Fin p) :
    job (p := p) (address hq hle i) = i.val := Nat.div_add_mod _ _

/-- There are no slot conflicts. -/
theorem address_injective (hq : 0 < q) (hle : q ≤ p) :
    Function.Injective (address hq hle) := by
  intro i j h
  apply Fin.ext
  rw [← job_address hq hle i, ← job_address hq hle j, h]

variable {S A : Type*}

/-- Unused slots of the last batch receive a dummy result. -/
def schedule (v : Fin p → A) (dummy : A) (z : Fin (batches p q) × Fin q) :=
  if h : job (p := p) z < p then v ⟨job (p := p) z, h⟩ else dummy

def simulate (hq : 0 < q) (hle : q ≤ p) (read : S → Fin p → A) (commit : S → (Fin p → A) → S)
    (dummy : A) (s : S) : S :=
  commit s (fun i => schedule (read s) dummy (address hq hle i))

theorem same_round (hq : 0 < q) (hle : q ≤ p) (read : S → Fin p → A)
    (commit : S → (Fin p → A) → S) (dummy : A) :
    simulate hq hle read commit dummy = fun s => commit s (read s) := by
  funext s
  apply congrArg (commit s)
  funext i
  simp [schedule, job_address, i.isLt]

/-- Theorem 11.3.1 (Brent). The t-round computation has identical output.
Its simulated duration is batches(p,q)·t. The two work bounds clear the
denominator q in the runtime comparison. -/
theorem brent (hq : 0 < q) (hle : q ≤ p) (read : S → Fin p → A)
    (commit : S → (Fin p → A) → S) (dummy : A) (s : S) (t : ℕ) :
    (simulate hq hle read commit dummy)^[t] s = (fun x => commit x (read x))^[t] s ∧
    work p t ≤ work q (batches p q * t) ∧ work q (batches p q * t) ≤ 2*work p t := by
  rw [same_round]
  refine ⟨rfl, ?_⟩
  unfold work
  rw [← Nat.mul_assoc q, ← Nat.mul_assoc 2]
  exact ⟨Nat.mul_le_mul_right _ (capacity hq hle).1,
    Nat.mul_le_mul_right _ (capacity hq hle).2.le⟩

/-- Problem 11.6. A sequential simulation of a polynomial processor
bound times a polylogarithmic time bound has a polynomial cost bound. -/
theorem sequential_polynomial {a b c d n t : ℕ}
    (hp : p ≤ c * n^a) (ht : t ≤ d * (Nat.log 2 n)^b) :
    work p t ≤ (c*d) * n^(a+b) := by
  calc
    _ ≤ (c * n^a)*(d * n^b) := Nat.mul_le_mul hp
      (ht.trans (Nat.mul_le_mul_left d (Nat.pow_le_pow_left (Nat.log_le_self _ _) _)))
    _ = _ := by rw [pow_add]; ring

/-- §11.8. Every output cell in find-root has exactly one enabled
writer, even though all processors may read the same parent pointer. -/
theorem crew_root {V : Type*} (parent : V → Option V) (root : V)
    (h : ∀ j, parent j = none ↔ j = root) (i : V) :
    ∃! ij : V × V, ij.1 = i ∧ parent ij.2 = none := by
  refine ⟨(i,root), ⟨rfl, (h root).mpr rfl⟩, ?_⟩
  exact fun ij hij => Prod.ext hij.1 ((h _).mp hij.2)

/-- A single copy can at most double per EREW round. -/
theorem erew_lower {copies : ℕ → ℕ} (h₀ : copies 0 ≤ 1)
    (step : ∀ k, copies (k+1) ≤ 2 * copies k) {n t : ℕ} (h : n ≤ copies t) :
    Nat.clog 2 n ≤ t := by
  apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
  have hb : ∀ k, copies k ≤ 2^k := by
    intro k
    induction k with
    | zero => exact h₀
    | succ k ih => rw [pow_succ']; exact (step k).trans (Nat.mul_le_mul_left _ ih)
  exact h.trans (hb t)

/-- CRCW find-max. All writes to the same losing flag agree. The
surviving indices are exactly those with maximal value, including ties. -/
theorem crcw_max {V X : Type*} [LinearOrder X] (value : V → X) (i : V) :
    (¬ ∃ j, value i < value j) ↔ ∀ j, value j ≤ value i := by
  simp [not_lt]

end Algorithmics.ParallelWork
