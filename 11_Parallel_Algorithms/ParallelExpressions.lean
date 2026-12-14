import Mathlib.Algebra.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # §11.5 Parallel evaluation of expressions

A cut composes three linear fractional transformations. Four coefficients
suffice for each transformation. The nonzero hypotheses explicitly rule
out poles at intermediate results.
-/

namespace Algorithmics.ParallelExpressions

structure Map4 where
  a : ℚ
  b : ℚ
  c : ℚ
  d : ℚ

namespace Map4

def den (f : Map4) (x : ℚ) := f.c*x+f.d

def eval (f : Map4) (x : ℚ) := (f.a*x+f.b)/f.den x

def identity : Map4 := ⟨1,0,0,1⟩

theorem identity_eval (x : ℚ) : identity.eval x = x := by simp [identity, eval, den]

/-- Problem 11.11. Multiplication in outer-to-inner order. -/
def compose (g f : Map4) : Map4 :=
  ⟨g.a*f.a + g.b*f.c, g.a*f.b + g.b*f.d,
   g.c*f.a + g.d*f.c, g.c*f.b + g.d*f.d⟩

theorem compose_den (g f : Map4) (x : ℚ) (hf : f.den x ≠ 0) :
    (g.compose f).den x = g.den (f.eval x) * f.den x := by
  unfold den at hf
  simp only [den, compose, eval]
  field_simp
  ring

theorem compose_eval (g f : Map4) (x : ℚ) (hf : f.den x ≠ 0) :
    (g.compose f).eval x = g.eval (f.eval x) := by
  rw [eval, compose_den _ _ _ hf, div_mul_eq_div_div_swap,
    show g.eval (f.eval x) = (g.a*f.eval x + g.b) / g.den (f.eval x) from rfl]
  congr 1
  unfold den at hf
  simp only [compose, eval, den]
  field_simp
  ring

end Map4

inductive Op | add | sub | mul | div

def Op.eval : Op → ℚ → ℚ → ℚ
  | .add, x, y => x+y
  | .sub, x, y => x-y
  | .mul, x, y => x*y
  | .div, x, y => x/y

/-- If left is true then the constant k is the left child. The distinction
is essential for subtraction and division. -/
def action (left : Bool) (k : ℚ) : Op → Map4
  | .add => ⟨1,k,0,1⟩
  | .sub => if left then ⟨-1,k,0,1⟩ else ⟨1,-k,0,1⟩
  | .mul => ⟨k,0,0,1⟩
  | .div => if left then ⟨0,k,1,0⟩ else ⟨1,0,0,k⟩

theorem action_eval (left : Bool) (k x : ℚ) (op : Op) :
    (action left k op).eval x = if left then op.eval k x else op.eval x k := by
  cases op <;> cases left <;> simp [action, Map4.eval, Map4.den, Op.eval] <;> ring

def cut (g f : Map4) (left : Bool) (k : ℚ) (op : Op) := g.compose ((action left k op).compose f)

/-- A cut preserves the value transmitted to the grandparent. -/
theorem cut_eval (g f : Map4) (left : Bool) (k x : ℚ) (op : Op)
    (hf : f.den x ≠ 0) (ha : (action left k op).den (f.eval x) ≠ 0) :
    (cut g f left k op).eval x =
      g.eval (if left then op.eval k (f.eval x) else op.eval (f.eval x) k) := by
  have hd : ((action left k op).compose f).den x ≠ 0 := by
    rw [Map4.compose_den _ _ _ hf]
    exact mul_ne_zero ha hf
  rw [cut, Map4.compose_eval _ _ _ hd, Map4.compose_eval _ _ _ hf, action_eval]

inductive Expr
  | leaf (v : ℚ)
  | node (op : Op) (l r : Expr)

def leaves : Expr → ℕ
  | .leaf _ => 1
  | .node _ l r => leaves l + leaves r

def naiveSteps : Expr → ℕ
  | .leaf _ => 0
  | .node _ l r => max (naiveSteps l) (naiveSteps r) + 1

/-- Problem 11.10. A left-deep expression can require a sequential number
of rounds. -/
theorem five_operands : ∃ t, leaves t = 5 ∧ naiveSteps t = 4 := by
  exact ⟨.node .add (.node .mul (.node .sub (.node .add (.leaf 1) (.leaf 2))
    (.leaf 3)) (.leaf 4)) (.leaf 5), rfl, rfl⟩

/-- Each phase discards the odd-numbered leaves until one remains. -/
def remaining (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k+1 => max 1 (remaining n k / 2)

theorem reduction_rounds (n k : ℕ) (hn : 0 < n) (hk : n ≤ 2^k) :
    remaining n k = 1 := by
  have he : ∀ i, remaining n i = max 1 (n / 2^i) := by
    intro i
    induction i with
    | zero => simp [remaining, Nat.one_le_iff_ne_zero.mpr hn.ne']
    | succ i ih => rw [remaining, ih, pow_succ, ← Nat.div_div_eq_div_mul]; omega
  rw [he, max_eq_left]
  exact Nat.div_le_of_le_mul (by simpa)

end Algorithmics.ParallelExpressions
