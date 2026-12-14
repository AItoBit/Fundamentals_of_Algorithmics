import Mathlib.FieldTheory.Finite.Basic

/-! # §§7.7–7.8 • Squaring, modular arithmetic, and the RSA identity

These are mathematical correctness results. No confidentiality or computational
hardness claim is made. -/

namespace Algorithmics.DivideConquer

/-- §7.7. The sequential reference algorithm, extended to exponent zero. -/
def expoSeq (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | 1 => a
  | n+2 => expoSeq a (n+1) * a

theorem expoSeq_correct (a n : ℕ) : expoSeq a n = a^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => simp [expoSeq]
    | succ k => rw [expoSeq, ih, Nat.pow_succ a (k+1)]

/-- §7.7. One recursive call in each nontrivial case. -/
def expoDC (a n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n = 1 then a
  else if n % 2 = 0 then (expoDC a (n/2))^2
  else a * expoDC a (n-1)
termination_by n
decreasing_by all_goals omega

theorem expoDC_correct (a n : ℕ) : expoDC a n = a^n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [expoDC]
    split
    · subst n; rfl
    split
    · subst n; simp
    split
    · rw [ih _ (by omega), ← Nat.pow_mul, show n/2*2 = n by omega]
    · rw [ih _ (by omega), ← Nat.pow_succ', show (n-1).succ = n by omega]

/-- Equation 7.12. Include zero by the usual empty-product convention. -/
def dcCost (n : ℕ) : ℕ :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then dcCost (n/2) + 1
  else dcCost (n-1) + 1
termination_by n
decreasing_by all_goals omega

example : dcCost 29 = 7 ∧ dcCost 15 > dcCost 16 := by
  simp [dcCost]

/-- §§7.7–7.8. The square-and-multiply loop carries a residual base x,
an exponent i and an accumulator r. Taking z=0 disables modular reduction. -/
def powLoop (z x i r : ℕ) : ℕ :=
  if i = 0 then r % z
  else powLoop z (x^2 % z) (i/2) (if i%2 = 1 then r*x % z else r)
termination_by i
decreasing_by omega

/-- The invariant holds even if the accumulator has not yet been reduced.
Reducing on exit handles the special case z=1, i=0. -/
theorem powLoop_correct (z x i r : ℕ) : powLoop z x i r = (r * x^i) % z := by
  induction i using Nat.strongRecOn generalizing x r with
  | ind i ih =>
    rw [powLoop]
    split
    · subst i; simp
    rw [ih _ (by omega)]
    have base := (Nat.mod_modEq (x^2) z).pow (i/2)
    rw [← Nat.pow_mul] at base
    split
    · have h := (Nat.mod_modEq (r*x) z).mul base
      rw [mul_assoc, ← Nat.pow_succ', show (2*(i/2)).succ = i by omega] at h
      exact h
    · rw [show 2*(i/2) = i by omega] at base
      exact base.mul_left r

def expoIter (a n : ℕ) := powLoop 0 a n 1
def expoMod (a n z : ℕ) := powLoop z (a%z) n 1

theorem expoIter_correct (a n : ℕ) : expoIter a n = a^n := by
  simp [expoIter, powLoop_correct]

theorem expoMod_correct (a n z : ℕ) : expoMod a n z = a^n % z := by
  rw [expoMod, powLoop_correct, one_mul, ← Nat.pow_mod]

/-- §7.8. Count the squaring and the optional multiplication per bit. -/
def loopCost (n : ℕ) : ℕ :=
  if n = 0 then 0 else loopCost (n/2) + 1 + n%2
termination_by n
decreasing_by omega

theorem loopCost_bounds (n k : ℕ) (lo : 2^k ≤ n) (hi : n < 2^(k+1)) :
    k+1 ≤ loopCost n ∧ loopCost n ≤ 2*(k+1) := by
  induction k generalizing n with
  | zero =>
    have : n = 1 := by omega
    subst n
    simp [loopCost]
  | succ k ih =>
    have pos : 0 < 2^k := Nat.pow_pos (by decide)
    rw [pow_succ] at lo
    rw [pow_succ, pow_succ] at hi
    have := ih (n/2) (by omega) (by rw [pow_succ]; omega)
    rw [loopCost, if_neg (by omega)]
    omega

theorem loopCost_logarithmic (n : ℕ) (hn : 0 < n) :
    n.log2+1 ≤ loopCost n ∧ loopCost n ≤ 2*(n.log2+1) :=
  loopCost_bounds _ _ (Nat.log2_self_le hn.ne') Nat.lt_log2_self

/-- Problem 7.30. The two reduction rules used above. -/
theorem reduction_rules (x y z : ℕ) :
    x*y%z = (x%z)*(y%z)%z ∧ (x%z)^y%z = x^y%z :=
  ⟨Nat.mul_mod _ _ _, (Nat.pow_mod _ _ _).symm⟩

private theorem fermat_multiple (p a k : ℕ) (hp : p.Prime) :
    a ^ ((p-1)*k+1) ≡ a [MOD p] := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, pow_succ, pow_mul]
  by_cases ha : (a : ZMod p) = 0
  · rw [ha, mul_zero]
  · rw [ZMod.pow_card_sub_one_eq_one ha, one_pow, one_mul]

/-- §7.8. For distinct primes the RSA round trip works for every residue,
including messages divisible by one or both primes. -/
theorem rsa_roundtrip (p q e d a : ℕ) (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (inv : e*d % ((p-1)*(q-1)) = 1) (ha : a < p*q) :
    expoMod (expoMod a e (p*q)) d (p*q) = a := by
  rw [expoMod_correct, expoMod_correct, ← Nat.pow_mod, ← Nat.pow_mul]
  let k := e*d / ((p-1)*(q-1))
  have eq : e*d = (p-1)*(q-1)*k + 1 := by
    have h := Nat.mod_add_div (e*d) ((p-1)*(q-1))
    rw [inv, add_comm] at h
    exact h.symm
  have congr : a^(e*d) ≡ a [MOD p*q] := by
    rw [eq, ← Nat.modEq_and_modEq_iff_modEq_mul ((Nat.coprime_primes hp hq).mpr hne)]
    constructor
    · rw [mul_assoc]
      exact fermat_multiple _ _ _ hp
    · rw [mul_comm (p-1), mul_assoc]
      exact fermat_multiple _ _ _ hq
  exact Eq.trans congr (Nat.mod_eq_of_lt ha)

end Algorithmics.DivideConquer
