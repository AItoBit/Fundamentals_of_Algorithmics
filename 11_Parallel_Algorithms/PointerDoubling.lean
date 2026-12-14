import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Ring

/-! # §11.2. Tree reduction and pointer doubling

Associativity suffices for operations along a list, without commutativity.
The nil sentinel points to itself and contributes the identity element.
-/

namespace Algorithmics.PointerDoubling

variable {V M : Type*} [Monoid M]

/-- §11.2.1, a full tree with all leaves at the same depth. -/
inductive Tree (X : Type*) : ℕ → Type _
  | leaf (v : X) : Tree X 0
  | fork {k : ℕ} (l r : Tree X k) : Tree X (k+1)

def values : {k : ℕ} → Tree M k → List M
  | _, .leaf v => [v]
  | _, .fork l r => values l ++ values r

def reduce : {k : ℕ} → Tree M k → M
  | _, .leaf v => v
  | _, .fork l r => reduce l * reduce r

/-- At height k there are 2^k inputs. The k parallel reductions yield
the same product as a left-to-right scan. -/
theorem reduction {k : ℕ} (t : Tree M k) :
    (values t).length = 2^k ∧ reduce t = (values t).prod := by
  induction t with
  | leaf => simp [values, reduce]
  | @fork k l r ihl ihr =>
    simp [values, reduce, ihl, ihr, pow_succ, Nat.mul_two]

/-- The state consists of a current successor and aggregate for each item. -/
structure State (V M : Type*) where
  next : V → V
  val : V → M

def double (s : State V M) : State V M :=
  ⟨fun i => s.next (s.next i), fun i => s.val i * s.val (s.next i)⟩

/-- Product of k successive original values starting at i. -/
def walk (s : State V M) (i : V) : ℕ → M
  | 0 => 1
  | k+1 => s.val i * walk s (s.next i) k

theorem walk_add (s : State V M) (i : V) (m n : ℕ) :
    walk s i (m+n) = walk s i m * walk s (s.next^[m] i) n := by
  induction m generalizing i with
  | zero => simp [walk]
  | succ m ih =>
    rw [Nat.succ_add, walk, walk, ih, Function.iterate_succ_apply, mul_assoc]

/-- §11.2.2 loop invariant. Reads in each call of double use the same
snapshot. After k rounds each block spans 2^k original successors. -/
theorem invariant (s : State V M) (k : ℕ) (i : V) :
    (double^[k] s).next i = s.next^[2^k] i ∧
    (double^[k] s).val i = walk s i (2^k) := by
  induction k generalizing i with
  | zero => simp [walk]
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ, Nat.mul_two]
    simp only [double, (ih i).1, (ih i).2, (ih (s.next^[2^k] i)).1,
      (ih (s.next^[2^k] i)).2, Function.iterate_add_apply, walk_add, and_self]

/-- Problem 11.1. Flattening, with any supplied bound on distance to root. -/
theorem flatten (s : State V M) {i root : V} {d n : ℕ} (hd : d ≤ n)
    (hr : s.next root = root) (hi : s.next^[d] i = root) :
    (double^[Nat.clog 2 n] s).next i = root := by
  rw [(invariant s _ i).1]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hd.trans (Nat.le_pow_clog (by decide : 1 < 2) n))
  rw [hk, Nat.add_comm, Function.iterate_add_apply, hi, Function.iterate_fixed hr]

private theorem walk_terminal (s : State V M) {z : V} (hz : s.next z = z)
    (hv : s.val z = 1) (k : ℕ) : walk s z k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk, hz, hv, ih, one_mul]

/-- Problem 11.3. Apply at every list position with d equal to the
remaining suffix length. The result is the full ordered suffix product. -/
theorem paroper (s : State V M) {i z : V} {d n : ℕ} (hd : d ≤ n)
    (hz : s.next z = z) (hv : s.val z = 1) (hi : s.next^[d] i = z) :
    (double^[Nat.clog 2 n] s).val i = walk s i d := by
  rw [(invariant s _ i).2]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (hd.trans (Nat.le_pow_clog (by decide : 1 < 2) n))
  rw [hk, walk_add, hi, walk_terminal s hz hv, mul_one]

/-- Distance version. Multiplicative ℕ writes natural addition as the
monoid product. A last item carries zero, and every preceding item one. -/
theorem pardist (s : State V (Multiplicative ℕ)) {i z : V} {d n : ℕ}
    (hd : d+1 ≤ n) (hz : s.next z = z) (hv : s.val z = 1)
    (hi : s.next^[d+1] i = z) (hlast : s.val (s.next^[d] i) = 1)
    (hval : ∀ j < d, s.val (s.next^[j] i) = Multiplicative.ofAdd 1) :
    ((double^[Nat.clog 2 n] s).val i).toAdd = d := by
  rw [paroper s hd hz hv hi, walk_add, walk, hlast, walk, one_mul, mul_one]
  suffices ∀ k ≤ d, (walk s i k).toAdd = k from this d le_rfl
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_add, walk, hval k hk, walk, mul_one]
    change (walk s i k).toAdd + 1 = k + 1
    rw [ih (by omega)]

end Algorithmics.PointerDoubling
