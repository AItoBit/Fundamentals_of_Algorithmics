import Std

/-! # §§1.2–1.3, 1.6.3 • Four executable multiplication algorithms

The algorithms operate on natural numbers. The doubling algorithm includes
the last row (left entry one), as in Figures 1.2 and 1.7. -/

namespace Brassard.Preliminaries

/-- §1.3. Stop when the left column becomes zero, after processing the row
with left entry one. This also handles a zero multiplicand. -/
def russe (m n : Nat) : Nat :=
  if m = 0 then 0
  else (if m % 2 = 1 then n else 0) + russe (m / 2) (n+n)
termination_by m
decreasing_by omega

/-- Theorem 1.6.4. The right entry is arbitrary at each induction step. -/
theorem russe_correct (m n : Nat) : russe m n = m * n := by
  induction m using Nat.strongRecOn generalizing n with
  | ind m ih =>
    rw [russe]
    split
    · subst m; simp
    rw [ih (m/2) (by omega), Nat.mul_add]
    split
    · conv => rhs; lhs; rw [show m = 1 + (m/2 + m/2) by omega]
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    · conv => rhs; lhs; rw [show m = m/2 + m/2 by omega]
      rw [Nat.zero_add, Nat.add_mul]

/-- The literal repeat-until test printed on p. 7 would omit the last row.
On input (2,n) it would stop after seeing only the even row. -/
theorem last_row_required (n : Nat) (hn : 0 < n) :
    (if 2 % 2 = 1 then n else 0) ≠ russe 2 n := by
  rw [russe_correct]
  simp only [show 2 % 2 ≠ 1 by decide, if_false]
  omega

/-- One decimal lattice cell, split into its two diagonal contributions. -/
def cell (a b : Nat) : Nat := (a*b)%10 + 10*((a*b)/10)

theorem cell_eq (a b : Nat) : cell a b = a*b := Nat.mod_add_div _ _

/-- Multiply by a single digit in base b. A different cell implementation
can be used, for instance the diagonal split of Problem 1.9. -/
def column (mul : Nat → Nat → Nat) (b : Nat) (hb : 1 < b) (x d : Nat) : Nat :=
  if x = 0 then 0 else mul (x % b) d + b * column mul b hb (x / b) d
termination_by x
decreasing_by exact Nat.div_lt_self (by omega) hb

theorem column_eq {mul : Nat → Nat → Nat} (ok : ∀ i j, mul i j = i*j)
    (b : Nat) (hb : 1 < b) (x d : Nat) : column mul b hb x d = x*d := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    rw [column]
    split
    · subst x; simp
    rw [ok, ih (x/b) (Nat.div_lt_self (by omega) hb),
      ← Nat.mul_assoc, ← Nat.add_mul, Nat.mod_add_div]

/-- Figure 1.1(a). Rows include their place-value shifts. -/
def rows (mul : Nat → Nat → Nat) (b : Nat) (hb : 1 < b) (x y : Nat) : List Nat :=
  if y = 0 then [] else
    column mul b hb x (y % b) :: (rows mul b hb x (y/b)).map (b * ·)
termination_by y
decreasing_by exact Nat.div_lt_self (by omega) hb

private theorem scale_sum (b : Nat) (xs : List Nat) :
    (xs.map (b * ·)).sum = b * xs.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem rows_correct {mul : Nat → Nat → Nat} (ok : ∀ i j, mul i j = i*j)
    (b : Nat) (hb : 1 < b) (x y : Nat) : (rows mul b hb x y).sum = x*y := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    rw [rows]
    split
    · subst y; simp
    rw [List.sum_cons, scale_sum, column_eq ok, ih (y/b) (Nat.div_lt_self (by omega) hb),
      Nat.mul_left_comm b x, ← Nat.mul_add, Nat.mod_add_div]

/-- Figure 1.1(b). Reversing the row order leaves the answer unchanged. -/
theorem english_correct (x y : Nat) :
    (rows Nat.mul 10 (by decide) x y).reverse.sum = x*y := by
  rw [List.sum_reverse_nat]
  exact rows_correct (fun _ _ => rfl) _ _ _ _

/-- Figures 1.3–1.4. At depth k the nominal width is 2^k digits in
base b. At depth zero a single digit product uses the calculator. -/
def quarters (b : Nat) : Nat → Nat → Nat → Nat
  | 0, x, y => x*y
  | k+1, x, y =>
    let s := b^(2^k)
    quarters b k (x%s) (y%s) +
    s * quarters b k (x/s) (y%s) +
    s * quarters b k (x%s) (y/s) +
    s * (s * quarters b k (x/s) (y/s))

theorem quarters_correct (b k x y : Nat) : quarters b k x y = x*y := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    let s := b^(2^k)
    simp only [quarters, ih]
    calc
      _ = (x%s + s*(x/s))*(y%s + s*(y/s)) := by
        simp only [Nat.add_mul, Nat.mul_add, s]
        ac_rfl
      _ = _ := by rw [Nat.mod_add_div, Nat.mod_add_div]

/-- Figures 1.1, 1.2, 1.3 and 1.7. -/
example : rows Nat.mul 10 (by decide) 981 1234 = [3924,29430,196200,981000] := by
  simp [rows, column_eq (mul := Nat.mul) (fun _ _ => rfl)]
example : russe 981 1234 = 1210554 ∧ russe 490 2468 = 1209320 := by
  simp only [russe_correct]
  decide
example : quarters 10 2 981 1234 = 1210554 := by decide

/-- Problem 1.5. -/
example : russe 63 123 = 7749 ∧ russe 64 123 = 7872 := by
  simp only [russe_correct]
  decide

/-- Problems 1.6, 1.8 and 1.9. One split in base 10000, classic block
multiplication, and decimal lattice contributions all agree. -/
theorem calculator_examples :
    quarters 10000 1 31415975 8182818 = 257071205717550 ∧
    (rows Nat.mul 10000 (by decide) 31415975 8182818).sum = 257071205717550 ∧
    (rows cell 10 (by decide) 31415975 8182818).sum = 257071205717550 := by
  rw [quarters_correct, rows_correct (mul := Nat.mul) (fun _ _ => rfl), rows_correct cell_eq]
  decide

end Brassard.Preliminaries
