import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Real.Irrational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # §§1.4–1.6.3 • Notation, contradiction and primes -/

namespace Brassard.Preliminaries

/-! ## §1.4. Sets, functions and quantifiers -/

/-- Problem 1.10. Sets are insensitive to the ordering of their entries. -/
example : ({1,2,3} : Set ℕ) = {2,1,3} := by
  ext
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- Problem 1.11. An infinite set can be an element of a finite singleton. -/
theorem sizes :
    (∅ : Set ℕ).encard = 0 ∧ ({∅} : Set (Set ℕ)).encard = 1 ∧
    (Set.univ : Set ℕ).Infinite ∧ ({Set.univ} : Set (Set ℕ)).encard = 1 := by
  exact ⟨Set.encard_empty, Set.encard_singleton _, Set.infinite_univ, Set.encard_singleton _⟩

/-- §1.4.4. Inverse of a bijection. -/
theorem inverse_of_bijective {X Y : Type} (f : X → Y) (hf : Function.Bijective f) :
    ∃ g : Y → X, Function.LeftInverse g f ∧ Function.RightInverse g f :=
  ⟨(Equiv.ofBijective f hf).symm, (Equiv.ofBijective f hf).left_inv,
    (Equiv.ofBijective f hf).right_inv⟩

/-- Problem 1.12. The middle bit selects which of the other bits to read. -/
theorem truth_table (p q r : Bool) :
    ((p && q) || (!q && r)) = (if q then p else r) := by
  cases q <;> simp

/-- Problem 1.13. -/
theorem quantifier_duality {α : Type} (X : Set α) (P : α → Prop) :
    (¬ (∀ x ∈ X, P x) ↔ ∃ x ∈ X, ¬ P x) ∧
    (¬ (∃ x ∈ X, P x) ↔ ∀ x ∈ X, ¬ P x) := by
  simp

/-- §1.4.5. At most finitely many failures in the specified domain. -/
def AlmostAll {α : Type} (X : Set α) (P : α → Prop) := {x | x ∈ X ∧ ¬ P x}.Finite

def InfinitelyMany {α : Type} (X : Set α) (P : α → Prop) := {x | x ∈ X ∧ P x}.Infinite

/-- Problem 1.14. Both dualities apply also to arbitrary infinite domains. -/
theorem infinite_duality {α : Type} (X : Set α) (P : α → Prop) :
    (¬ AlmostAll X P ↔ InfinitelyMany X (fun x => ¬ P x)) ∧
    (¬ InfinitelyMany X P ↔ AlmostAll X (fun x => ¬ P x)) := by
  exact ⟨Iff.rfl, by simp [AlmostAll, InfinitelyMany]⟩

theorem infinitelyMany_nat (P : ℕ → Prop) :
    InfinitelyMany Set.univ P ↔ ∀ m : ℕ, ∃ n > m, P n := by
  simp only [InfinitelyMany, Set.infinite_iff_exists_gt, Set.mem_setOf_eq,
    Set.mem_univ, true_and, and_comm]

theorem almostAll_nat (P : ℕ → Prop) :
    AlmostAll Set.univ P ↔ ∃ m : ℕ, ∀ n > m, P n := by
  rw [← not_iff_not, (infinite_duality _ _).1, infinitelyMany_nat]
  simp

/-- Problem 1.15. Change of base assumes a valid intermediate base b. -/
theorem logarithms {a b x y : ℝ} (hb : 0 < b) (hb1 : b ≠ 1) (hx : 0 < x) (hy : 0 < y) :
    Real.logb a (x*y) = Real.logb a x + Real.logb a y ∧
    Real.logb a (x^y) = y * Real.logb a x ∧
    Real.logb a x = Real.logb b x / Real.logb b a ∧
    x ^ Real.logb b y = y ^ Real.logb b x := by
  refine ⟨Real.logb_mul hx.ne' hy.ne', Real.logb_rpow_eq_mul_logb_of_pos hx, ?_, ?_⟩
  · rw [div_eq_mul_inv, Real.inv_logb, mul_comm, Real.mul_logb hb.ne' hb1 (by linarith)]
  · apply Real.log_injOn_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    rw [Real.log_rpow hx, Real.log_rpow hy, Real.logb, Real.logb]
    ring

/-- Problem 1.16. Floor and ceiling at real inputs, including integers. -/
theorem rounding (x : ℝ) :
    x-1 < ⌊x⌋ ∧ (⌊x⌋ : ℝ) ≤ x ∧ x ≤ ⌈x⌉ ∧ (⌈x⌉ : ℝ) < x+1 :=
  ⟨sub_lt_iff_lt_add.mpr (Int.lt_floor_add_one x), Int.floor_le x,
    Int.le_ceil x, Int.ceil_lt_add_one x⟩

/-! ## §1.5. Two proofs by contradiction -/

/-- Newprime(P) uses the least factor greater than one of the product plus one. -/
def newPrime (P : Finset ℕ) := Nat.minFac ((∏ p ∈ P, p) + 1)

theorem newPrime_spec (P : Finset ℕ) (primes : ∀ p ∈ P, Nat.Prime p) :
    (newPrime P).Prime ∧ newPrime P ∉ P := by
  have pos : 0 < ∏ p ∈ P, p := Finset.prod_pos fun i hi => (primes i hi).pos
  have hp : (newPrime P).Prime := Nat.minFac_prime (by omega)
  refine ⟨hp, fun h => hp.not_dvd_one ?_⟩
  have dvd : newPrime P ∣ ∏ p ∈ P, p := Finset.dvd_prod_of_mem (fun p => p) h
  exact (Nat.dvd_add_iff_right dvd).mpr (Nat.minFac_dvd _)

/-- Theorem 1.5.1. Apply Newprime to the supposed finite set of all primes. -/
theorem euclid : {p : ℕ | Nat.Prime p}.Infinite := by
  intro finite
  obtain ⟨hp,hfresh⟩ := newPrime_spec finite.toFinset (fun _ h => finite.mem_toFinset.mp h)
  exact hfresh (finite.mem_toFinset.mpr hp)

/-- Problem 1.17. A computable witness larger than the requested bound. -/
def biggerPrime (n : ℕ) := Nat.minFac (n.factorial + 1)

theorem biggerPrime_spec (n : ℕ) : (biggerPrime n).Prime ∧ n < biggerPrime n := by
  have hn := Nat.factorial_pos n
  have hp : (biggerPrime n).Prime := Nat.minFac_prime (by omega)
  refine ⟨hp, lt_of_not_ge fun h => hp.not_dvd_one ?_⟩
  exact (Nat.dvd_add_iff_right (Nat.dvd_factorial hp.pos h)).mpr (Nat.minFac_dvd _)

/-- The termination argument for DumpEuclid gives a finite search interval. -/
theorem prime_in_window (n : ℕ) :
    ∃ p, n < p ∧ p ≤ biggerPrime n ∧ Nat.Prime p :=
  ⟨_, (biggerPrime_spec n).2, le_rfl, (biggerPrime_spec n).1⟩

/-- Theorem 1.5.2. The case split never assumes which pair is the witness. -/
theorem irrational_power_rational :
    ∃ x y : ℝ, Irrational x ∧ Irrational y ∧ ∃ q : ℚ, x ^ y = (q : ℝ) := by
  let t := Real.sqrt 2
  have ht : Irrational t := irrational_sqrt_two
  by_cases z : Irrational (t^t)
  · refine ⟨t^t,t,z,ht,2,?_⟩
    rw [← Real.rpow_mul (Real.sqrt_nonneg _), ← pow_two,
      show t^2 = (2 : ℝ) from Real.sq_sqrt (by norm_num), Real.rpow_two,
      show t^2 = (2 : ℝ) from Real.sq_sqrt (by norm_num)]
    norm_num
  · have rat : t^t ∈ Set.range ((↑) : ℚ → ℝ) := not_not.mp z
    obtain ⟨q,hq⟩ := rat
    exact ⟨t,t,ht,ht,q,hq.symm⟩

/-- Theorem 1.6.3, strengthened to all positive inputs. The empty
factorization accounts for one. Multiplicities are retained. -/
theorem prime_decomposition (n : ℕ) (hn : 0 < n) :
    ∃ ps : List ℕ, ps.prod = n ∧ ∀ p ∈ ps, Nat.Prime p :=
  ⟨n.primeFactorsList, Nat.prod_primeFactorsList hn.ne',
    fun _ h => Nat.prime_of_mem_primeFactorsList h⟩

/-- A product congruent to three modulo four has such a factor. -/
private theorem factor_three (xs : List ℕ) (h : xs.prod % 4 = 3) :
    ∃ p ∈ xs, p % 4 = 3 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    rw [List.prod_cons, Nat.mul_mod] at h
    by_cases ha : a % 4 = 3
    · exact ⟨a,List.mem_cons_self,ha⟩
    have e : xs.prod % 4 = 3 := by
      have : a%4 = 0 ∨ a%4 = 1 ∨ a%4 = 2 := by omega
      rcases this with e|e|e <;> rw [e] at h <;> omega
    obtain ⟨p,hp,he⟩ := ih e
    exact ⟨p,List.mem_cons_of_mem _ hp,he⟩

/-- Problem 1.18. Applying the factor lemma to 4 n! - 1 excludes every
prime at most n, hence yields infinitely many primes of the required form. -/
theorem infinitely_many_primes_three : {p : ℕ | p.Prime ∧ p % 4 = 3}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  let y := 4*n.factorial - 1
  have pos := Nat.factorial_pos n
  have py : 0 < y := by unfold y; omega
  obtain ⟨ps,prod,primes⟩ := prime_decomposition y py
  obtain ⟨p,hp,he⟩ := factor_three ps (by rw [prod]; unfold y; omega)
  have prime := primes p hp
  refine ⟨p,⟨prime,he⟩,lt_of_not_ge fun small => prime.not_dvd_one ?_⟩
  have dvd : p ∣ y := prod ▸ List.dvd_prod hp
  apply (Nat.dvd_add_iff_right dvd).mpr
  rw [show y + 1 = 4*n.factorial by unfold y; omega]
  exact dvd_mul_of_dvd_right (Nat.dvd_factorial prime.pos small) _

/-- The analogous inference for residue one fails even for two prime factors. -/
example : (3*7 : ℕ) % 4 = 1 ∧ 3 % 4 ≠ 1 ∧ 7 % 4 ≠ 1 := by decide

end Brassard.Preliminaries
