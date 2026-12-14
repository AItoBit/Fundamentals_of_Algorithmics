import Std

/-! # §§1.6–1.6.3 • Valid induction and a failed induction step -/

namespace Brassard.Preliminaries

/-- §1.6.1. The recursive square algorithm. -/
def sq : Nat → Nat
  | 0 => 0
  | n+1 => 2*(n+1) + sq n - 1

theorem sq_correct (n : Nat) : sq n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sq, ih, show (n+1)^2 = n^2 + 2*n + 1 by grind]
    omega

/-- A herd is given by its membership predicate. -/
def Uniform {H C : Type} (colour : H → C) (A : H → Prop) : Prop :=
  ∀ x y, A x → A y → colour x = colour y

/-- §1.6.2. The argument works precisely when an overlap witness is available. -/
theorem uniform_union {H C : Type} (colour : H → C) (A B : H → Prop)
    (ua : Uniform colour A) (ub : Uniform colour B) (shared : ∃ h, A h ∧ B h) :
    Uniform colour (fun h => A h ∨ B h) := by
  obtain ⟨h,ha,hb⟩ := shared
  have eq : ∀ x, A x ∨ B x → colour x = colour h :=
    fun x hx => hx.elim (fun ax => ua x h ax ha) (fun bx => ub x h bx hb)
  exact fun x y hx hy => (eq x hx).trans (eq y hy).symm

/-- Counterexample to the purported Theorem 1.6.2. The two one-horse
subsets have no shared horse and the two-horse herd has different colours. -/
theorem two_horses :
    Uniform id (fun x : Bool => x ≠ true) ∧
    Uniform id (fun x : Bool => x ≠ false) ∧
    ¬ (∃ x : Bool, x ≠ true ∧ x ≠ false) ∧
    ¬ Uniform id (fun _ : Bool => True) := by
  unfold Uniform
  decide

/-- Problem 1.25. The least-number principle proved by ordinary induction
on a witness; a successor is least exactly when no earlier witness exists. -/
theorem least_number (S : Nat → Prop) (nonempty : ∃ n, S n) :
    ∃ k, S k ∧ ∀ j, S j → k ≤ j := by
  obtain ⟨n,hn⟩ := nonempty
  have bounded : ∀ m : Nat, (∃ j, j ≤ m ∧ S j) → ∃ k, S k ∧ ∀ j, S j → k ≤ j := by
    intro m
    induction m with
    | zero =>
      rintro ⟨j,hj,h⟩
      exact ⟨j,h,fun _ _ => by omega⟩
    | succ m ih =>
      rintro ⟨j,hj,h⟩
      by_cases existsEarlier : ∃ i, i ≤ m ∧ S i
      · exact ih existsEarlier
      refine ⟨j,h,fun i hi => ?_⟩
      have : ¬ i ≤ m := fun e => existsEarlier ⟨i,e,hi⟩
      omega
  exact bounded n ⟨n,Nat.le_refl _,hn⟩

/-- Problem 1.24. Apply the least-number principle to offsets from an
arbitrary integer lower bound and contradict minimality at the predecessor. -/
theorem simple_induction (P : Int → Prop) (a : Int) (base : P a)
    (step : ∀ n, a < n → P (n-1) → P n) : ∀ n, a ≤ n → P n := by
  intro n hn
  apply Classical.byContradiction
  intro bad
  have ex : ∃ k : Nat, ¬ P (a + k) :=
    ⟨(n-a).toNat, by rw [show a + ((n-a).toNat : Int) = n by omega]; exact bad⟩
  obtain ⟨k,hk,hmin⟩ := least_number _ ex
  cases k with
  | zero => exact hk (by simpa using base)
  | succ k =>
    apply hk
    apply step _ (by omega)
    rw [show a + ((k+1 : Nat) : Int) - 1 = a + k by omega]
    exact Classical.byContradiction fun h => by have := hmin k h; omega

/-- Problem 1.26 and §1.6.3. Strong induction on integers with an extended
(possibly empty) basis and a restriction Q on the eligible instances. -/
theorem general_induction (P Q : Int → Prop) (a b : Int) (_hab : a ≤ b)
    (base : ∀ n, a ≤ n → n < b → Q n → P n)
    (step : ∀ n, b ≤ n → Q n → (∀ j, a ≤ j → j < n → Q j → P j) → P n) :
    ∀ n, a ≤ n → Q n → P n := by
  have upto : ∀ m : Int, a ≤ m → ∀ j, a ≤ j → j < m → Q j → P j := by
    refine simple_induction (fun m => ∀ j, a ≤ j → j < m → Q j → P j) a ?_ ?_
    · intro j hj hja; omega
    intro m hm ih j hj hjm qj
    by_cases small : j < b
    · exact base j hj small qj
    by_cases last : j = m-1
    · subst j
      exact step _ (by omega) qj ih
    exact ih _ hj (by omega) qj
  exact fun n hn qn => upto (n+1) (by omega) n hn (by omega) qn

/-- Problem 1.21. Sums over the first n positive integers. -/
def partialSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => partialSum f n + f (n+1)

theorem twice_sum (n : Nat) : 2 * partialSum id n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [partialSum, Nat.mul_add, ih, id_eq]; grind

theorem sum_cubes (n : Nat) :
    partialSum (fun k => k^3) n = (partialSum id n)^2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialSum, ih, partialSum, id_eq]
    have := twice_sum n
    grind

/-- Problem 1.23. The exponential doubles faster than the cube after 10. -/
private theorem cube_le_exp (n : Nat) (hn : 10 ≤ n) : n^3 ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 9
    · subst n; decide
    specialize ih (by omega)
    have bound := Nat.pow_le_pow_left (show 4*(n+1) ≤ 5*n by omega) 3
    rw [Nat.mul_pow, Nat.mul_pow] at bound
    rw [Nat.pow_succ 2 n]
    omega

theorem cube_gt_exp_iff (n : Nat) : n^3 > 2^n ↔ 2 ≤ n ∧ n ≤ 9 := by
  by_cases hn : 10 ≤ n
  · have := cube_le_exp n hn
    omega
  have small : ∀ i : Fin 10, i.val^3 > 2^i.val ↔ 2 ≤ i.val ∧ i.val ≤ 9 := by decide
  exact small ⟨n,by omega⟩

end Brassard.Preliminaries
