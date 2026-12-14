import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Real.GoldenRatio

/-! Chapter 8. Rolling diagonals for Pascal's triangle and the World Series.
Coordinates (i,j) read the entries (i-1,j) and (i,j-1) on the last diagonal.
An array of width w+1 stores the part with i ≤ w. -/
namespace Algorithmics.Dynamic

section Grid
variable {α : Type} (z : α) (left bottom : ℕ → α) (combine : α → α → α)

def get (a : Array α) (i : ℕ) := a[i]?.getD z

theorem get_tab {k i : ℕ} (f : Fin k → α) (h : i < k) :
    get z (Array.ofFn f) i = f ⟨i,h⟩ := by
  simp [get, h]

def diagonal (w : ℕ) : ℕ → Array α
  | 0 => Array.ofFn fun _ : Fin (w+1) => left 0
  | s+1 =>
    let prev := diagonal w s
    Array.ofFn fun k : Fin (w+1) =>
      if k.val = 0 then left (s+1)
      else if k.val = s+1 then bottom k.val
      else combine (get z prev (k.val-1)) (get z prev k.val)

/-- At most two such arrays are live during the update. -/
theorem diagonal_width (w s : ℕ) :
    (diagonal z left bottom combine w s).size = w+1 := by
  cases s <;> simp only [diagonal, Array.size_ofFn]

theorem diagonal_correct (F : ℕ → ℕ → α)
    (hl : ∀ j, F 0 j = left j)
    (hb : ∀ i, F (i+1) 0 = bottom (i+1))
    (hr : ∀ i j, F (i+1) (j+1) = combine (F i (j+1)) (F (i+1) j))
    (w s i j : ℕ) (hw : i ≤ w) (hs : i+j = s) :
    get z (diagonal z left bottom combine w s) i = F i j := by
  induction s generalizing i j with
  | zero =>
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst i j
    rw [diagonal, get_tab _ _ (by omega), hl]
  | succ s ih =>
    rw [diagonal, get_tab _ _ (by omega)]
    dsimp
    cases i with
    | zero =>
      have hj : j = s+1 := by omega
      simp [hl, hj]
    | succ i =>
      cases j with
      | zero => simp [hb, show i = s by omega]
      | succ j =>
        simp only [Nat.succ_ne_zero, if_false, if_neg (show i+1 ≠ s+1 by omega),
          Nat.add_sub_cancel]
        rw [hr, ih i (j+1) (by omega) (by omega), ih (i+1) j hw (by omega)]
end Grid

/-! §8.1.1. Each row of Pascal's triangle is a diagonal of the grid.
Use j = n-k, thus storing only k+1 entries per row. -/

def pascal (n k : ℕ) :=
  if k ≤ n then get 0 (diagonal 0 (fun _ => 1) (fun _ => 1) (· + ·) k n) k
  else 0

theorem pascal_correct (n k : ℕ) : pascal n k = n.choose k := by
  unfold pascal
  split
  · rename_i h
    have hp := diagonal_correct (0:ℕ) (fun _ => 1) (fun _ => 1) (· + ·)
      (fun i j => (i+j).choose i) (by simp) (by simp)
      (fun i j => by
        simp only [Nat.add_succ, Nat.succ_add]
        rw [Nat.choose_succ_succ]) k n k (n-k) (by omega) (by omega)
    simpa [Nat.add_sub_of_le h] using hp
  · exact (Nat.choose_eq_zero_of_lt (by omega)).symm

/-- Problem 8.1. Count child calls and exclude the original invocation. -/
def childCalls : ℕ → ℕ → ℕ
  | 0, _ | _, 0 => 0
  | n+1, k+1 => if k = n then 0 else childCalls n k + childCalls n (k+1) + 2

theorem childCalls_exact (n k : ℕ) (h : k ≤ n) :
    childCalls n k + 2 = 2 * n.choose k := by
  induction n generalizing k with
  | zero => have : k = 0 := by omega
            subst k
            rfl
  | succ n ih =>
    cases k with
    | zero => simp [childCalls]
    | succ k =>
      by_cases he : k = n
      · subst k; simp [childCalls]
      · rw [childCalls, if_neg he, Nat.choose_succ_succ]
        have h₁ := ih k (by omega)
        have h₂ := ih k.succ (by omega)
        simp only [Nat.succ_eq_add_one] at h₂ ⊢
        omega

/-! §8.1.2. Exact rational arithmetic. The unused corner P(0,0) is
filled with 1 and never read by an interior cell. -/

def prob (p : ℚ) : ℕ → ℕ → ℚ
  | 0, _ => 1
  | _+1, 0 => 0
  | i+1, j+1 => p * prob p i (j+1) + (1-p) * prob p (i+1) j

def series (p : ℚ) (n : ℕ) :=
  get 0 (diagonal 0 (fun _ => 1) (fun _ => 0)
    (fun a b => p*a + (1-p)*b) n (n+n)) n

/-- Problem 8.8. The rolling algorithm computes the recurrence exactly. -/
theorem series_correct (p : ℚ) (n : ℕ) : series p n = prob p n n :=
  diagonal_correct _ _ _ _ (prob p) (fun _ => by rw [prob]) (fun _ => by rw [prob])
    (fun _ _ => by rw [prob]) _ _ _ _ (Nat.le_refl _) rfl

theorem prob_bounds (p : ℚ) (hp : 0 ≤ p) (hq : p ≤ 1) (i j : ℕ) :
    0 ≤ prob p i j ∧ prob p i j ≤ 1 := by
  induction i, j using prob.induct with
  | case1 | case2 => simp [prob]
  | case3 i j hl hr =>
    rw [prob]
    have hq' := sub_nonneg.mpr hq
    constructor
    · exact add_nonneg (mul_nonneg hp hl.1) (mul_nonneg hq' hr.1)
    · have h := add_le_add (mul_le_mul_of_nonneg_left hl.2 hp)
        (mul_le_mul_of_nonneg_left hr.2 hq')
      simpa using h

/-- Swapping teams complements the answer away from the unused corner. -/
theorem prob_symm (p : ℚ) (i j : ℕ) (h : 0 < i+j) :
    prob p i j + prob (1-p) j i = 1 := by
  induction i, j using prob.induct with
  | case1 j => cases j <;> first | omega | simp [prob]
  | case2 i => simp [prob]
  | case3 i j hl hr =>
    conv_lhs => rhs; rw [prob]
    rw [prob]
    have he := hl (by omega)
    have hf := hr (by omega)
    rw [sub_sub_cancel]
    linear_combination p * he + (1-p) * hf

/-- Problems 8.4–8.5. Exact probabilities for a best-of-seven series. -/
theorem best_of_seven :
    series (9/20) 4 = 25069581 / 64000000 ∧
    series (11/20) 4 = 38930419 / 64000000 := by
  rw [series_correct, series_correct]
  norm_num [prob]

/-- Problem 8.6. A second calculation using the four winning binomial terms. -/
theorem seven_binomial :
    let p : ℚ := 9/20
    series p 4 = (Nat.choose 7 4:ℚ)*p^4*(1-p)^3 + (Nat.choose 7 5:ℚ)*p^5*(1-p)^2 +
      (Nat.choose 7 6:ℚ)*p^6*(1-p) + p^7 := by
  dsimp
  rw [best_of_seven.1]
  norm_num [Nat.choose]

/-- Problem 8.7. With nonzero probability of a decisive match, condition
on that outcome. The result satisfies the original equation including ties. -/
theorem series_ties (p q r : ℚ) (h : p+q+r = 1) (hd : 0 < p+q) (i j : ℕ) :
    let P := prob (p/(p+q))
    P (i+1) (j+1) = p * P i (j+1) + q * P (i+1) j + r * P (i+1) (j+1) := by
  dsimp
  rw [prob, show r = 1-(p+q) by linarith]
  field_simp
  ring

end Algorithmics.Dynamic
