import Std

/-! # Chapter 4, §§4.1–4.4. Control structures and cost models

Counts are natural numbers. Exact identities and explicit uniform bounds distinguish
the instance size, the iteration count, and the cost of the body. The costs of a loop
entry, a comparison and an addition are parameters, not measured runtimes.
-/
namespace Algorithmics.Control

-- §4.2.1 and §4.2.2. One initialization, m+1 tests, m increments and m jumps.
def loopCost (m t c : Nat) := c + (m+1)*c + m*t + m*c + m*c

theorem loopCost_form (m t c : Nat) : loopCost m t c = (t + 3*c)*m + 2*c := by
  unfold loopCost
  grind

theorem empty_loop (t c : Nat) : loopCost 0 t c = 2*c := by simp [loopCost_form]

-- Problem 4.3. Apply at each size beyond the common threshold for m,t ≥ 1.
theorem loop_bounds {m t c : Nat} (hm : 0 < m) (ht : 0 < t) :
    m*t ≤ loopCost m t c ∧ loopCost m t c ≤ (1+5*c)*(m*t) := by
  have h := Nat.le_mul_of_pos_right m ht
  have h₁ := Nat.mul_le_mul_left c h
  have h₂ := Nat.le_mul_of_pos_right c hm
  unfold loopCost
  grind

def total (t : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => total t n + t (n+1)

theorem constant_body (c m : Nat) : total (fun _ => c) m = m*c := by
  induction m with
  | zero => simp [total]
  | succ n ih => simp [total, ih, Nat.succ_mul]

-- Linear digit cost on iteration k gives a quadratic sum.
theorem linear_body (c m : Nat) : 2*total (fun k => c*k) m = c*m*(m+1) := by
  induction m with
  | zero => simp [total]
  | succ n ih => rw [total, Nat.mul_add, ih]; grind

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fib (n+1) + fib n

def fibIter : Nat → Nat × Nat
  | 0 => (1,0)
  | n+1 =>
    let (i,j) := fibIter n
    let j' := i+j
    (j'-i, j')

-- Problem 4.4. The subtraction uses the updated second register.
theorem fibIter_correct (k : Nat) : fibIter (k+1) = (fib k, fib (k+1)) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fibIter, ih, fib.eq_3 k]; simp [Nat.add_comm]

-- §4.2.3, (4.1). Unit and linear addition work are covered by h n ≤ c*n (n≥2).
def fibCost (a : Nat) (h : Nat → Nat) : Nat → Nat
  | 0 | 1 => a
  | n+2 => fibCost a h (n+1) + fibCost a h n + h (n+2)

theorem fibCost_bounds {a c : Nat} {h : Nat → Nat} (ha : 0 < a)
    (hh : ∀ i, 2 ≤ i → h i ≤ c*i) (n : Nat) :
    fib (n+1) ≤ fibCost a h n ∧
    fibCost a h n + c*(n+4) ≤ (a + 5*c)*fib (n+1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 | 1 => simp [fibCost, fib]; omega
    | n+2 =>
      have h₁ := ih n (by omega)
      have h₂ := ih (n+1) (by omega)
      have h₃ := hh (n+2) (by omega)
      rw [fibCost, fib.eq_3 (n+1), Nat.mul_add]
      grind

-- §4.2.4. Left, equal and right branches of binary search on an inclusive interval.
theorem binary_step {i j : Nat} (h : i < j) :
    let k := (i+j)/2
    k-i ≤ (j-i+1)/2 ∧ 1 ≤ (j-i+1)/2 ∧ j-k = (j-i+1)/2 := by
  dsimp; omega

-- Problem 4.10. Multiplication avoids a rounding convention.
theorem halving {d : Nat → Nat} (hs : ∀ i, d (i+1) ≤ d i / 2) (k : Nat) :
    2^k * d k ≤ d 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (show 2*d (k+1) ≤ d k by
      have := hs k; omega)) ih

-- (4.2) and Problem 4.11. The upper recurrence alone needs no monotonicity.
theorem halving_cost {t : Nat → Nat} {b c : Nat} (hc : t 1 ≤ c)
    (hs : ∀ n, 2 ≤ n → t n ≤ b+t (n/2)) (n : Nat) (hn : 0 < n) :
    t n ≤ c + b*n.log2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [Nat.log2_def]
    split
    next h =>
      have := ih (n/2) (by omega) (by omega)
      have := hs n h
      rw [Nat.mul_add, Nat.mul_one]; omega
    next h =>
      have e : n = 1 := by omega
      simpa [e] using hc

-- Problem 4.13. Sorted distinct keys, zero-based rank of a guaranteed hit.
def binIters (n rank : Nat) : Nat :=
  if _h : n ≤ 1 then 0 else
    let k := (n-1)/2
    if rank = k then 1
    else if rank < k then 1 + binIters k rank
    else 1 + binIters (n/2) (rank-k-1)
termination_by n
decreasing_by all_goals omega

theorem binIters_best {n : Nat} (h : 2 ≤ n) : binIters n ((n-1)/2) = 1 := by
  rw [binIters]; simp [show ¬n ≤ 1 by omega]

theorem binIters_rightmost (n : Nat) : binIters n (n-1) = n.log2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [binIters, Nat.log2_def]
    by_cases hn : n ≤ 1
    · simp [hn, show ¬2 ≤ n by omega]
    · have h := ih (n/2) (by omega)
      simp [hn, show 2 ≤ n by omega, show n-1 ≠ (n-1)/2 by omega,
        show ¬n-1 < (n-1)/2 by omega, show n-1-(n-1)/2-1 = n/2-1 by omega, h,
        Nat.add_comm]

-- §4.3. A list of bucket occupancies separates s = length from n = sum.
def emitCost (a b d : Nat) : List Nat → Nat
  | [] => 0
  | u :: us => d + (1+u)*a + u*b + emitCost a b d us

theorem emit_formula (a b c d : Nat) (us : List Nat) :
    c + emitCost a b d us = c + (a+d)*us.length + (a+b)*us.sum := by
  induction us with
  | nil => simp [emitCost]
  | cons u us ih => rw [emitCost, List.length_cons, List.sum_cons]; grind

theorem barometer (us : List Nat) : emitCost 1 0 0 us = us.length + us.sum := by
  simpa using emit_formula 1 0 0 0 us

-- §4.4. Each extra key contributes n comparisons to selection sort.
def selectTests : Nat → Nat
  | 0 => 0
  | n+1 => selectTests n + n

theorem select_exact (n : Nat) : 2 * selectTests n = n*(n-1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [selectTests, Nat.mul_add, ih]; cases n <;> simp only [Nat.succ_sub_one] <;> grind

-- Insertion sort. shifts i counts shifts when inserting key i, zero based.
def insertionTests (shifts : Nat → Nat) : Nat → Nat
  | 0 | 1 => 0
  | n+2 => insertionTests shifts (n+1) + shifts (n+1) + 1

theorem insertion_bounds {shifts : Nat → Nat} (h : ∀ i, shifts i ≤ i) (n : Nat) :
    n ≤ insertionTests shifts n + 1 ∧ insertionTests shifts n ≤ insertionTests id n := by
  induction n with
  | zero => simp [insertionTests]
  | succ n ih =>
    cases n with
    | zero => simp [insertionTests]
    | succ n => rw [insertionTests, insertionTests.eq_3 id]; simp only [id]; have := h (n+1); omega

theorem insertion_worst (n : Nat) :
    2 * (insertionTests id (n+1) + 1) = (n+1)*(n+2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [insertionTests]; simp only [id]; grind

-- Problem 4.14. A sorted input requires only the final test at each insertion.
theorem insertion_best (n : Nat) : insertionTests (fun _ => 0) (n+1) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [insertionTests, ih]

-- Euclid. After two divisions the larger operand is at most half its former value.
theorem remainder_half {m n : Nat} (hm : 0 < m) (h : m ≤ n) : 2*(n%m) < n := by
  have h₁ := Nat.mod_lt n hm
  have h₂ : n%m ≤ n-m := by rw [Nat.mod_eq_sub_mod h]; exact Nat.mod_le _ _
  omega

def divisions (m n : Nat) : Nat :=
  if h : m = 0 then 0 else 1 + divisions (n%m) m
termination_by m
decreasing_by exact Nat.mod_lt _ (by omega)

theorem divisions_bound (m n : Nat) (h : m ≤ n) : divisions m n ≤ 2*n.log2 + 1 := by
  induction n using Nat.strongRecOn generalizing m with
  | ind n ih =>
    rw [divisions]
    split
    · omega
    next hm =>
      rw [divisions]
      split
      · omega
      next hr =>
        have hh := remainder_half (by omega : 0 < m) h
        have h₁ := ih (n%m) (by omega) (m%(n%m)) (Nat.le_of_lt (Nat.mod_lt _ (by omega)))
        have h₂ : (n%m).log2 < n.log2 := by
          apply (Nat.log2_lt hr).mpr
          have h₃ := Nat.lt_log2_self (n := n)
          rw [Nat.pow_succ] at h₃
          omega
        omega

-- (4.3). The recursive plan performs two transfers and one single-disk move.
def hanoi : Nat → Nat
  | 0 => 0
  | n+1 => hanoi n + 1 + hanoi n

theorem hanoi_exact (n : Nat) : hanoi n + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hanoi, Nat.pow_succ]; omega

theorem hanoi_64 : 500000000000 * 366 * 24 * 3600 < hanoi 64 := by
  have := hanoi_exact 64
  omega

-- §4.4, determinant by cofactor expansion. Both linear and cubic overhead
-- fit the same envelope. The extra 2*c*n² in the invariant pays for the next step.
def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

theorem determinant_bounds {t h : Nat → Nat} {c : Nat} (h₅ : 0 < t 5)
    (step : ∀ i, 5 ≤ i → t (i+1) = (i+1)*t i + h (i+1))
    (cost : ∀ i, 5 ≤ i → h (i+1) ≤ c*(i+1)^3) (n : Nat) (hn : 5 ≤ n) :
    fact n ≤ 120*t n ∧ t n + 2*c*n^2 ≤ (t 5 + 50*c)*fact n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hbase : n = 5
    · rw [hbase, show fact 5 = 120 by rfl]
      grind
    cases n with
    | zero => omega
    | succ i =>
      have hi : 5 ≤ i := by omega
      obtain ⟨hl,hu⟩ := ih i (by omega) hi
      have hl' := Nat.mul_le_mul_left (i+1) hl
      have hu' := Nat.mul_le_mul_left (i+1) hu
      have hh := cost i hi
      have cushion : (i+1)^3 + 2*(i+1)^2 ≤ (i+1)*(2*i^2) := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hi
        rw [hk]
        have h₁ := Nat.zero_le (k^3)
        have h₂ := Nat.zero_le (k^2)
        grind
      have hc := Nat.mul_le_mul_left c cushion
      rw [step i hi, fact]
      grind

-- Problems 4.1 and 4.2. Count visits to the innermost statement.
theorem rectangular_count (n : Nat) : n*(n^2*n^3) = n^6 := by grind

def triangularRow (n : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => triangularRow n i + (n-i)

theorem triangularRow_exact (n i : Nat) (hi : i ≤ n) :
    2*triangularRow n i + i*i = 2*n*i+i := by
  induction i with
  | zero => simp [triangularRow]
  | succ i ih =>
    have := ih (by omega)
    rw [triangularRow]
    have := Nat.sub_add_cancel (show i ≤ n by omega)
    grind

theorem triangular_count (n i : Nat) (hi : i ≤ n) :
    6*total (triangularRow n) i + i^3 = 3*n*i*(i+1) + i := by
  induction i with
  | zero => simp [total]
  | succ i ih =>
    have h₁ := ih (by omega)
    have h₂ := triangularRow_exact n (i+1) hi
    rw [total]
    grind

theorem cubic_count (n : Nat) :
    6 * total (triangularRow n) n = 2*n^3 + 3*n^2 + n := by
  have := triangular_count n n (Nat.le_refl n)
  grind

end Algorithmics.Control
