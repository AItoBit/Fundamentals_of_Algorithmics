import Mathlib.NumberTheory.Wilson
import Mathlib.Data.Real.GoldenRatio

/-! §§2.5–2.7. Arithmetic costs and Fibonacci algorithms. -/
namespace Algorithmics.Elementary

/-- §2.5. Wilson's test. The cost of evaluating the factorial is not constant. -/
def wilson (n : ℕ) := decide (n ∣ (n-1).factorial + 1)

theorem wilson_correct {n : ℕ} (h : 1 < n) : wilson n = true ↔ Nat.Prime n := by
  rw [wilson, decide_eq_true_eq, ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one,
    Nat.prime_iff_fac_equiv_neg_one (by omega : n ≠ 1), eq_neg_iff_add_eq_zero]

/-- §2.7.1. The recursive expansion has n! leaves if expansion stops at size 1. -/
def determinantLeaves : ℕ → ℕ
  | 0 => 1
  | n+1 => (n+1)*determinantLeaves n

theorem determinantLeaves_eq (n : ℕ) : determinantLeaves n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih => rw [determinantLeaves, ih, Nat.factorial_succ]

/-- Compare the two cost functions once n is large enough. -/
theorem factorial_dominates (n : ℕ) (h : 6 ≤ n) : n^3 < n.factorial := by
  induction n, h using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ]
    have h₁ := Nat.pow_le_pow_left (show 2*(n+1) ≤ 3*n by omega) 3
    rw [Nat.mul_pow, Nat.mul_pow] at h₁
    have h₂ := Nat.mul_le_mul_right n.factorial (show 4 ≤ n+1 by omega)
    omega

/-- §2.7.5. Direct recursion. -/
def fibrec : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n+2 => fibrec (n+1) + fibrec n

theorem fibrec_eq (n : ℕ) : fibrec n = n.fib := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n h₁ h₂ => rw [fibrec, h₁, h₂, Nat.fib_add_two, Nat.add_comm]

/-- §2.5 and §2.7.5. The subtraction uses the updated second register. -/
def fibState : ℕ → ℕ × ℕ
  | 0 => (1,0)
  | n+1 =>
    let (i,j) := fibState n
    let j' := i+j
    (j'-i,j')

def fibiter (n : ℕ) := (fibState n).2

theorem fib_invariant (n : ℕ) :
    fibState (n+1) = (n.fib, (n+1).fib) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [fibState, ih, Nat.fib_add_two]; simp

theorem fibiter_correct (n : ℕ) : fibiter n = fibrec n := by
  rw [fibrec_eq, fibiter]
  cases n with
  | zero => rfl
  | succ n => rw [fib_invariant]

theorem fibiter_100 : fibiter 100 = 354224848179261915075 := by
  rw [fibiter_correct, fibrec_eq]
  norm_num

/-- Total calls, counting the root. -/
def totalCalls : ℕ → ℕ
  | 0 | 1 => 1
  | n+2 => totalCalls n + totalCalls (n+1) + 1

theorem totalCalls_exact (n : ℕ) : totalCalls n + 1 = 2 * (n+1).fib := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n h₁ h₂ => rw [totalCalls, Nat.fib_add_two (n := n+1)]; omega

/-- Problem 2.24. Number of nodes labelled i in the recursion tree rooted at n. -/
def calls (i : ℕ) : ℕ → ℕ
  | 0 => if i = 0 then 1 else 0
  | 1 => if i = 1 then 1 else 0
  | n+2 => (if i = n+2 then 1 else 0) + calls i n + calls i (n+1)

theorem calls_positive (i n : ℕ) (hi : 0 < i) : calls i n = (n+1-i).fib := by
  induction n using Nat.twoStepInduction with
  | zero => simp [calls, hi.ne', Nat.sub_eq_zero_of_le hi]
  | one =>
    by_cases h : i = 1
    · subst i; rfl
    · simp [calls, h, Nat.sub_eq_zero_of_le (show 2 ≤ i by omega)]
  | more n h₁ h₂ =>
    rw [calls, h₁, h₂]
    by_cases h : i = n+2
    · subst i; simp
    rw [if_neg h, zero_add]
    by_cases h' : n+2 < i
    · simp [Nat.sub_eq_zero_of_le (show n+1 ≤ i by omega),
        Nat.sub_eq_zero_of_le (show n+1+1 ≤ i by omega),
        Nat.sub_eq_zero_of_le (show n+2+1 ≤ i by omega)]
    · rw [show n+2+1-i = n+1-i+2 by omega, Nat.fib_add_two,
        show n+1+1-i = n+1-i+1 by omega]

theorem calls_zero (n : ℕ) : calls 0 (n+1) = n.fib := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n h₁ h₂ => rw [calls, h₁, h₂, Nat.fib_add_two]; simp

/-- Problem 2.23. A strict error below 1/2 gives a unique nearest integer. -/
theorem nearest_fibonacci (n : ℕ) :
    |Real.goldenRatio ^ n / Real.sqrt 5 - (n.fib : ℝ)| < 1 / 2 := by
  rw [Real.coe_fib_eq, ← sub_div, sub_sub_cancel, abs_div, abs_pow,
    abs_of_nonneg (Real.sqrt_nonneg _)]
  have hc : |Real.goldenConj| ≤ 1 :=
    abs_le.mpr ⟨Real.neg_one_lt_goldenConj.le, Real.goldenConj_neg.le.trans zero_le_one⟩
  have hp : |Real.goldenConj| ^ n ≤ 1 := pow_le_one₀ (abs_nonneg _) hc
  have hs : 2 < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  rw [div_lt_div_iff₀ (by linarith : 0 < Real.sqrt 5) (by norm_num : (0:ℝ) < 2)]
  linarith

/-! Problem 2.25. Enumerate the legal words, prove membership and absence
of duplicates, then count the words by splitting on their initial bits. -/

def no00 : List Bool → Prop
  | [] | [_] => True
  | a :: b :: xs => (a = true ∨ b = true) ∧ no00 (b :: xs)

def words : ℕ → List (List Bool)
  | 0 => [[]]
  | 1 => [[false],[true]]
  | n+2 => (words (n+1)).map (true :: ·) ++ (words n).map (false :: true :: ·)

theorem no00_true (xs : List Bool) : no00 (true :: xs) ↔ no00 xs := by
  cases xs <;> simp [no00]

theorem words_spec (xs : List Bool) (n : ℕ) :
    xs ∈ words n ↔ xs.length = n ∧ no00 xs := by
  induction n using Nat.twoStepInduction generalizing xs with
  | zero => cases xs <;> simp [words, no00]
  | one =>
    match xs with
    | [] => simp [words]
    | [b] => cases b <;> simp [words, no00]
    | x :: y :: ys => simp [words]
  | more n h₁ h₂ =>
    match xs with
    | [] | [false] => simp [words]
    | true :: xs => simp [words, no00_true, h₂]
    | false :: false :: xs => simp [words, no00]
    | false :: true :: xs => simp [words, no00, no00_true, h₁]

theorem words_nodup (n : ℕ) : (words n).Nodup := by
  induction n using Nat.twoStepInduction with
  | zero | one => decide
  | more n h₁ h₂ =>
    rw [words, List.nodup_append]
    refine ⟨h₂.map (by intro a b h; simpa using h), h₁.map (by intro a b h; simpa using h), ?_⟩
    simp

theorem words_length (n : ℕ) : (words n).length = (n+2).fib := by
  induction n using Nat.twoStepInduction with
  | zero | one => rfl
  | more n h₁ h₂ =>
    rw [words, List.length_append, List.length_map, List.length_map, h₁, h₂,
      Nat.fib_add_two (n := n+2), Nat.add_comm]

end Algorithmics.Elementary
