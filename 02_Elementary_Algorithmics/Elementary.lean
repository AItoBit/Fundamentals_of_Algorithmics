import Std

/-! Chapter 2. Problems, cost comparisons, GCD and Fibonacci algorithms.
Costs count the particular operations named in the statements. All time
comparisons use integers in a common unit to avoid floating-point rounding. -/

namespace Algorithmics.Elementary

/-! §§2.2–2.3. A specification relates admissible inputs to allowed outputs.
Compare two implementations on every instance, before grouping by size. -/

structure Problem (α β : Type) where
  valid : α → Prop
  accepts : α → β → Prop
  size : α → Nat

def Solves {α β} (p : Problem α β) (f : α → β) :=
  ∀ x, p.valid x → p.accepts x (f x)

def Comparable {α : Type} (f g : α → Nat) :=
  ∃ c : Nat, 0 < c ∧ ∀ x, f x ≤ c * g x ∧ g x ≤ c * f x

theorem comparable_trans {α} {f g h : α → Nat}
    (hfg : Comparable f g) (hgh : Comparable g h) : Comparable f h := by
  obtain ⟨c, hc, h₁⟩ := hfg
  obtain ⟨d, hd, h₂⟩ := hgh
  refine ⟨c*d, Nat.mul_pos hc hd, fun x => ⟨?_, ?_⟩⟩
  · rw [Nat.mul_assoc]
    exact Nat.le_trans (h₁ x).1 (Nat.mul_le_mul_left c (h₂ x).1)
  · rw [Nat.mul_comm c, Nat.mul_assoc]
    exact Nat.le_trans (h₂ x).2 (Nat.mul_le_mul_left d (h₁ x).2)

/-- §2.4. The average over any nonempty sample cannot exceed its worst case.
The inequality is cross-multiplied and also valid for an empty sample. -/
theorem sum_le_worst (sample : List Nat) (w : Nat) (h : ∀ t ∈ sample, t ≤ w) :
    sample.sum ≤ sample.length * w := by
  induction sample with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih (fun t ht => h t (by simp [ht]))) (h x (by simp))

/-- §2.5. Addition, multiplication and assignment with bounded unit prices. -/
theorem unit_cost (a m s ta tm ts : Nat) :
    a * ta + m * tm + s * ts ≤ (a+m+s) * max (max ta tm) ts := by
  rw [Nat.add_mul, Nat.add_mul]
  exact Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul_left a (by omega)) (Nat.mul_le_mul_left m (by omega)))
    (Nat.mul_le_mul_left s (by omega))

def sumTo : Nat → Nat
  | 0 => 0
  | n+1 => sumTo n + (n+1)

theorem sumTo_exact (n : Nat) : 2 * sumTo n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumTo, Nat.mul_add, ih]
    grind

/-! §2.6. Times in 100-microsecond ticks. -/
def exponential (n : Nat) := 2^n
def cubic (n : Nat) := 100*n^3
def year := 365 * 86400 * 10000

def MaxAffordable (t : Nat → Nat) (budget k : Nat) :=
  ∀ n : Nat, t n ≤ budget ↔ n ≤ k

theorem max_of_boundary {t : Nat → Nat} {b k : Nat}
    (mono : ∀ i j, i ≤ j → t i ≤ t j) (ok : t k ≤ b) (bad : b < t (k+1)) :
    MaxAffordable t b k := by
  intro n
  constructor
  · intro hn
    apply Nat.le_of_not_gt
    intro h
    exact Nat.not_lt_of_ge (Nat.le_trans (mono (k+1) n (by omega)) hn) bad
  · exact fun h => Nat.le_trans (mono n k h) ok

theorem exp_mono (i j : Nat) (h : i ≤ j) : exponential i ≤ exponential j :=
  Nat.pow_le_pow_right (by decide) h

theorem cube_mono (i j : Nat) (h : i ≤ j) : cubic i ≤ cubic j :=
  Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h 3)

/-- Problem 2.15. A year is taken to be exactly 365 days. -/
theorem annual_limits :
    MaxAffordable exponential year 38 ∧ MaxAffordable exponential (year*100) 44 ∧
    MaxAffordable cubic year 1466 ∧ MaxAffordable cubic (year*100) 6806 :=
  ⟨max_of_boundary exp_mono (by decide) (by decide),
   max_of_boundary exp_mono (by decide) (by decide),
   max_of_boundary cube_mono (by decide) (by decide),
   max_of_boundary cube_mono (by decide) (by decide)⟩

theorem small_sizes : ∀ n : Fin 20, 0 < n.val → exponential n.val < cubic n.val := by decide

theorem large_sizes (n : Nat) (h : 20 ≤ n) : cubic n < exponential n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc]
    generalize eq : 20+k = n at ih ⊢
    have h : 20 ≤ n := by omega
    unfold cubic exponential at *
    rw [Nat.pow_succ 2]
    have hn : (n+1)^3 ≤ 2*n^3 := by
      have hh := Nat.pow_le_pow_left (show 4*(n+1) ≤ 5*n by omega) 3
      rw [Nat.mul_pow, Nat.mul_pow] at hh
      omega
    omega

/-- §2.6. Picking the better method at the exact crossover. -/
theorem hybrid (n : Nat) (hn : 0 < n) :
    (if n < 20 then exponential n else cubic n) = min (exponential n) (cubic n) := by
  split
  · rename_i h
    exact (Nat.min_eq_left (Nat.le_of_lt (small_sizes ⟨n,h⟩ hn))).symm
  · exact (Nat.min_eq_right (Nat.le_of_lt (large_sizes n (by omega)))).symm

/-- Problem 2.6. The n log n model uses base ten. Times are cross-multiplied. -/
theorem tenfold_scaling :
    10000^2 = 100 * 1000^2 ∧ 3*(10000*4) = 40*(1000*3) := by decide

/-- Problem 2.7. Compare seconds, then bound the faster time in days. -/
theorem square_vs_cube (n : Nat) (h : n^2 * 86400 < n^3) :
    86400 < n ∧ 20000000 * 365 < n^2 := by
  rw [Nat.pow_succ] at h
  have hn : 86400 < n := by
    exact Nat.lt_of_not_ge (fun h' => Nat.not_lt_of_ge (Nat.mul_le_mul_left _ h') h)
  exact ⟨hn, Nat.lt_of_lt_of_le (by decide : 20000000*365 < 86401^2)
    (Nat.pow_le_pow_left hn 2)⟩

/-- Problem 2.8. The first positive crossover occurs at 26, taking 676 days. -/
theorem first_square_vs_exp :
    (∀ n : Fin 26, 0 < n.val → 2^n.val ≤ n.val^2 * 86400) ∧
    26^2 * 86400 < 2^26 ∧ 26^2 = 676 := by decide

/-- §2.7.3, Problem 2.18. Even a factor two in size destroys constant-factor
equivalence of exponential costs, e.g. bits versus two-bit units. -/
theorem exp_size_sensitive (c : Nat) : c * 2^c < 2^(2*c) := by
  rw [Nat.two_mul, Nat.pow_add]
  exact (Nat.mul_lt_mul_right (Nat.pow_pos (by decide))).mpr Nat.lt_two_pow_self

/-- §§2.7.3, 2.8. Problems 2.19–2.21. Costs of a linear scan of the padded
operands and a rectangular grid of elementary products. -/
def digitScan (m n : Nat) := max m n
def digitGrid (m n : Nat) := m*n

theorem digitScan_bounds (m n : Nat) :
    digitScan m n ≤ m+n ∧ m+n ≤ 2 * digitScan m n := by unfold digitScan; omega

/-- Problem 2.20. Each iteration scans the current left operand and the
right operand, which grows by one bit. This model charges a combined scan. -/
def russianCost : Nat → Nat → Nat
  | 0, _ => 0
  | m+1, n => (m+1+n) + russianCost m (n+1)

theorem russianCost_exact (m n : Nat) : russianCost m n = m*(m+n) := by
  induction m generalizing n with
  | zero => simp [russianCost]
  | succ m ih => rw [russianCost, ih]; grind

theorem russianCost_orientation (m n : Nat) (h : m ≤ n) :
    digitGrid m n ≤ russianCost m n ∧ russianCost m n ≤ 2*digitGrid m n ∧
    n^2 ≤ russianCost n m ∧ russianCost n m ≤ 2*n^2 := by
  rw [russianCost_exact, russianCost_exact, digitGrid, Nat.pow_two]
  have h₁ := Nat.mul_le_mul_left m h
  have h₂ := Nat.mul_le_mul_left n h
  rw [Nat.mul_add, Nat.mul_add n]
  omega

/-! §2.7.4. Descending divisibility tests and Euclid's algorithm. -/

def searchGcd (m n : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | k+1 =>
    if k+1 ∣ m ∧ k+1 ∣ n then (k+1,1)
    else let r := searchGcd m n k
         (r.1,r.2+1)

theorem searchGcd_exact (m n k : Nat) (hm : 0 < m) (hk : m.gcd n ≤ k) :
    searchGcd m n k = (m.gcd n, k + 1 - m.gcd n) := by
  have hg := Nat.gcd_pos_of_pos_left n hm
  induction k with
  | zero => omega
  | succ k ih =>
    rw [searchGcd]
    split
    · rename_i h
      have := Nat.le_of_dvd hg (Nat.dvd_gcd h.1 h.2)
      congr 1 <;> omega
    · rename_i h
      have hle : m.gcd n ≤ k := by
        by_cases he : k+1 = m.gcd n
        · exact False.elim (h (he.symm ▸ And.intro (Nat.gcd_dvd_left m n) (Nat.gcd_dvd_right m n)))
        · omega
      rw [ih hle]
      simp only [Prod.mk.injEq, true_and]
      omega

theorem bruteGcd_correct {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    searchGcd m n (min m n) = (m.gcd n, min m n + 1 - m.gcd n) :=
  searchGcd_exact m n _ hm (Nat.le_min.mpr
    ⟨Nat.le_of_dvd hm (Nat.gcd_dvd_left m n), Nat.le_of_dvd hn (Nat.gcd_dvd_right m n)⟩)

def euclid (m n : Nat) : Nat :=
  if _h : m = 0 then n else euclid (n % m) m
termination_by m
decreasing_by exact Nat.mod_lt _ (by omega)

theorem euclid_correct (m n : Nat) : euclid m n = m.gcd n := by
  induction m, n using euclid.induct with
  | case1 n => simp [euclid]
  | case2 m n h ih => rw [euclid, dif_neg h, ih, ← Nat.gcd_rec]

/-- §2.7.4 and Problem 2.22. The two factorizations and remainder traces. -/
theorem gcd_examples :
    120 = 2^3*3*5 ∧ 700 = 2^2*5^2*7 ∧ euclid 120 700 = 20 ∧
    606 = 2*3*101 ∧ 979 = 11*89 ∧ euclid 606 979 = 1 := by
  rw [euclid_correct, euclid_correct]
  decide

/-- §2.7.6. Express the reported time bounds in milliseconds. -/
theorem fft_example {old new : Nat} (ho : 26*60*1000 < old) (hn : new < 2500) :
    624*new < old := by omega

end Algorithmics.Elementary
