import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-! # Divide and conquer • §§7.1, 7.2, 7.6

Three-product integer multiplication, a terminating generic template, the
equal-size recurrence on powers, and the seven noncommutative block products.
-/
namespace Algorithmics.DivideConquer

/-- §7.1. The middle coefficient follows from one additional multiplication.
The identity justifies both natural number subtractions even when there is a carry. -/
theorem cross_terms (w x y z : ℕ) :
    (w+x)*(y+z) - w*y - x*z = w*z + x*y := by
  rw [show (w+x)*(y+z) = w*z + x*y + x*z + w*y by ring]
  omega

/-- The parameter k is the number of splits. Base b, depth k corresponds
to a nominal input width of 2^k. A leaf may also handle an extra carry digit. -/
def karatsuba (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, u, v => u*v
  | k+1, u, v =>
    let s := b^(2^k)
    let w := u/s
    let x := u%s
    let y := v/s
    let z := v%s
    let p := karatsuba b k w y
    let q := karatsuba b k x z
    let r := karatsuba b k (w+x) (y+z)
    s*s*p + s*(r-p-q) + q

theorem karatsuba_correct (b k u v : ℕ) : karatsuba b k u v = u*v := by
  induction k generalizing u v with
  | zero => rfl
  | succ k ih =>
    let s := b^(2^k)
    simp only [karatsuba, ih, cross_terms]
    calc
      _ = (u%s + s*(u/s)) * (v%s + s*(v/s)) := by dsimp [s]; ring
      _ = _ := by rw [Nat.mod_add_div, Nat.mod_add_div]

example : karatsuba 10 2 981 1234 = 1210554 ∧ karatsuba 10 2 5678 6789 = 38547942 := by
  decide

/-- §7.2. The arity is fixed. Sizes can vary between siblings, and
the user of the template has to justify that every recursive call shrinks. -/
structure Template (I O : Type) (arity : ℕ) where
  size : I → ℕ
  small : I → Bool
  basic : I → O
  split : I → Fin arity → I
  combine : I → (Fin arity → O) → O
  shrinks : ∀ i, small i = false → ∀ j, size (split i j) < size i

variable {I O : Type} {arity : ℕ}

def Template.run (t : Template I O arity) (i : I) : O :=
  if t.small i = true then t.basic i
  else t.combine i (fun j => t.run (t.split i j))
termination_by t.size i
decreasing_by exact t.shrinks i (by simp_all) _

/-- Local base-case and recombination proofs imply correctness on every input. -/
theorem Template.correct (t : Template I O arity) (Spec : I → O → Prop)
    (base : ∀ i, t.small i = true → Spec i (t.basic i))
    (join : ∀ i, t.small i = false → ∀ r, (∀ j, Spec (t.split i j) (r j)) →
      Spec i (t.combine i r)) (i : I) : Spec i (t.run i) := by
  induction i using (measure t.size).wf.induction with
  | h i ih =>
    rw [Template.run]
    split
    · exact base _ ‹_›
    · have h : t.small i = false := by simp_all
      exact join i h _ (fun j => ih _ (t.shrinks i h j))

/-- Equation 7.1 on exact powers. For size b^k, q = b^r is the growth
of the work outside calls for a degree-r overhead polynomial d*n^r. -/
def treeCost (a q d c : ℕ) : ℕ → ℕ
  | 0 => c
  | k+1 => a * treeCost a q d c k + d*q^(k+1)

/-- Exact geometric identity, rearranged to avoid subtraction. For a ≠ q
it uniquely determines the cost in terms of a^k and q^k. -/
theorem treeCost_geometric (a q d c k : ℕ) :
    a * treeCost a q d c k + (q*c)*a^k + d*q*q^k =
    q * treeCost a q d c k + (a*c + d*q)*a^k := by
  induction k with
  | zero => simp [treeCost]; ring
  | succ k ih =>
    rw [treeCost, pow_succ, pow_succ]
    have := congrArg (a * ·) ih
    grind

theorem treeCost_balanced (a d c k : ℕ) :
    treeCost a a d c k = a^k * (c+d*k) := by
  induction k with
  | zero => simp [treeCost]
  | succ k ih => rw [treeCost, ih, pow_succ]; ring

/-- §7.6. Blocks can themselves be square matrices. -/
structure Blocks (R : Type) where
  a : R
  b : R
  c : R
  d : R

variable {R : Type} [Ring R]

def classicBlocks (x y : Blocks R) : Blocks R :=
  ⟨x.a*y.a + x.b*y.c, x.a*y.b + x.b*y.d,
   x.c*y.a + x.d*y.c, x.c*y.b + x.d*y.d⟩

/-- Equations 7.9 and 7.10, in the order of the seven displayed products. -/
def strassen (x y : Blocks R) : Blocks R :=
  let m₁ := (x.c+x.d-x.a)*(y.d-y.b+y.a)
  let m₂ := x.a*y.a
  let m₃ := x.b*y.c
  let m₄ := (x.a-x.c)*(y.d-y.b)
  let m₅ := (x.c+x.d)*(y.b-y.a)
  let m₆ := (x.b-x.c+x.a-x.d)*y.d
  let m₇ := x.d*(y.a+y.d-y.b-y.c)
  ⟨m₂+m₃, m₁+m₂+m₅+m₆, m₁+m₂+m₄-m₇, m₁+m₂+m₄+m₅⟩

theorem strassen_correct (x y : Blocks R) : strassen x y = classicBlocks x y := by
  unfold strassen classicBlocks
  dsimp only
  congr 1 <;> noncomm_ring

end Algorithmics.DivideConquer
