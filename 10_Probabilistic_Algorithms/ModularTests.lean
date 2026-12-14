import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring

/-! # §§10.6.2 and 10.7.4. Modular tests and splitting

The strong test takes a factorization n - 1 = 2^s t as input. Its
correctness on primes and its implication of the Fermat test are
independent of the composite strong-liar density estimate.
-/
namespace Algorithmics.ModularTests

/-- Theorem 10.6.1 (Fermat). -/
theorem fermat {n a : ℕ} (hn : Nat.Prime n) (ha : 0 < a) (han : a < n) :
    a ^ (n-1) ≡ 1 [MOD n] := by
  letI : Fact (Nat.Prime n) := ⟨hn⟩
  have h : (a : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.not_le.mpr han) (Nat.le_of_dvd ha hd)
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
  exact ZMod.pow_card_sub_one_eq_one h

/-- A decomposition suitable for the Miller–Rabin test. -/
theorem decompose {n : ℕ} (hn : 4 < n) (ho : Odd n) :
    ∃ s t : ℕ, 0 < s ∧ Odd t ∧ n - 1 = 2^s * t := by
  obtain ⟨s,t,ht,h⟩ := Nat.exists_eq_two_pow_mul_odd (show n - 1 ≠ 0 by omega)
  refine ⟨s,t,?_,ht,h⟩
  rcases ho with ⟨u,hu⟩
  rcases ht with ⟨v,hv⟩
  cases s with
  | zero => simp at h; omega
  | succ s => exact s.succ_pos

section
variable {R : Type*} [Ring R]

/-- Membership predicate after the initial modular exponentiation. -/
def strong (x : R) (s : ℕ) : Prop :=
  x = 1 ∨ ∃ i < s, x^(2^i) = -1

theorem strong_step (x : R) (s : ℕ) :
    strong x (s+1) ↔ strong x s ∨ x^(2^s) = -1 := by
  unfold strong
  constructor
  · rintro (h | ⟨i,hi,h⟩)
    · exact Or.inl (Or.inl h)
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl (Or.inr ⟨i,hlt,h⟩)
      · exact Or.inr h
  · rintro ((h | ⟨i,hi,h⟩) | h)
    · exact Or.inl h
    · exact Or.inr ⟨i, by omega,h⟩
    · exact Or.inr ⟨s, by omega,h⟩

/-- Problem 10.15. Strong witnesses pass Fermat, even in a ring with zero divisors. -/
theorem strong_implies_one (x : R) (s : ℕ) (h : strong x s) : x^(2^s) = 1 := by
  induction s with
  | zero => simpa [strong] using h
  | succ s ih =>
    rw [pow_succ, pow_mul]
    rcases (strong_step x s).mp h with h | h
    · simp [ih h]
    · simp [h]

theorem strong_of_one [NoZeroDivisors R] (x : R) (s : ℕ) (h : x^(2^s) = 1) :
    strong x s := by
  induction s with
  | zero => simpa [strong] using h
  | succ s ih =>
    rw [pow_succ, pow_mul, sq_eq_one_iff] at h
    exact (strong_step x s).mpr (h.imp_left ih)

/-- Executable repeated-squaring loop. -/
def scan [DecidableEq R] (x : R) : ℕ → Bool
  | 0 => false
  | s+1 => decide (x = -1) || scan (x^2) s

theorem scan_spec [DecidableEq R] (x : R) (s : ℕ) :
    scan x s = true ↔ ∃ i < s, x^(2^i) = -1 := by
  induction s generalizing x with
  | zero => simp [scan]
  | succ s ih =>
    rw [scan, Bool.or_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (h | ⟨i,hi,h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · exact ⟨i+1, by omega, by rw [pow_succ', pow_mul]; exact h⟩
    · rintro ⟨i,hi,h⟩
      cases i with
      | zero => exact Or.inl (by simpa using h)
      | succ i =>
        rw [pow_succ', pow_mul] at h
        exact Or.inr ⟨i, by omega, h⟩
end

def btest (n a s t : ℕ) : Bool :=
  let x := (a : ZMod n)^t
  decide (x = 1) || scan x s

theorem btest_spec (n a s t : ℕ) :
    btest n a s t = true ↔ strong ((a : ZMod n)^t) s := by
  simp [btest, scan_spec, strong]

theorem btest_implies_fermat {n a s t : ℕ} (h : n-1 = 2^s * t)
    (ht : btest n a s t = true) : a^(n-1) ≡ 1 [MOD n] := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, h, mul_comm, pow_mul]
  exact strong_implies_one _ _ ((btest_spec ..).mp ht)

/-- Theorem 10.6.2, prime case. All allowed bases pass. -/
theorem prime_passes {n a s t : ℕ} (hn : Nat.Prime n) (ha : 0 < a) (han : a < n)
    (h : n-1 = 2^s * t) : btest n a s t = true := by
  letI : Fact (Nat.Prime n) := ⟨hn⟩
  have hf := fermat hn ha han
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, h, mul_comm, pow_mul] at hf
  exact (btest_spec ..).mpr (strong_of_one _ _ hf)

/-- The composite density bound is an explicit hypothesis here.
The sample space consists of the n-3 allowed bases 2 through n-2.
For k independent draws, at most a fraction 4^(-k) of tuples pass. -/
theorem repeated_bound (n count k : ℕ) (density : 4 * count ≤ n - 9) :
    4^k * count^k ≤ (n-3)^k := by
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by omega) k

/-- The Fermat converse fails. The strong test detects this particular base. -/
example : 4^14 ≡ 1 [MOD 15] ∧ btest 15 4 1 7 = false := by decide

/-- A strong false witness from page 346. -/
example : btest 289 158 5 9 = true ∧ 289 = 17^2 := by decide

/-- Theorem 10.7.1 and Problem 10.37. The conclusion itself establishes
compositeness, so no separate assumption of compositeness is needed. -/
theorem split_square {a b n : ℕ} (ha : 0 < a) (han : a < n) (hbn : b < n)
    (hne : a ≠ b) (hopp : a+b ≠ n) (hs : a^2 ≡ b^2 [MOD n]) :
    1 < Nat.gcd (a+b) n ∧ Nat.gcd (a+b) n < n ∧ Nat.gcd (a+b) n ∣ n := by
  have hcop : Nat.gcd (a+b) n ≠ 1 := by
    intro hg
    have hc : (a+b) * a ≡ (a+b) * b [MOD n] := by
      convert hs.add_right (a*b) using 1 <;> ring
    rw [Nat.gcd_comm] at hg
    exact hne ((hc.cancel_left_of_coprime hg).eq_of_lt_of_lt han hbn)
  have hlt : Nat.gcd (a+b) n ≠ n := by
    intro he
    have hd := Nat.gcd_dvd_left (a+b) n
    rw [he] at hd
    exact hopp (Nat.eq_of_dvd_of_lt_two_mul (by omega) hd (by omega))
  have hg := Nat.gcd_pos_of_pos_left n (show 0 < a+b by omega)
  have hub := Nat.gcd_le_right (a+b) (show 0 < n by omega)
  exact ⟨by omega, by omega, Nat.gcd_dvd_right _ _⟩

example : 2012^2 ≡ 1127^2 [MOD 2537] ∧ Nat.gcd (2012+1127) 2537 = 43 := by decide

end Algorithmics.ModularTests
