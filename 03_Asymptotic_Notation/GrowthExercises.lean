import Asymptotic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Chapter 3 exercises. Exponents, oscillations and counterexamples. -/
namespace Algorithmics.Growth

-- Problem 3.8. The comparison uses the exact integer inequality 3^100 < 2^159.
theorem log_three : Real.logb 2 3 < 1.59 := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  apply (Real.rpow_lt_rpow_iff (by norm_num) (by positivity) (show (0:ℝ) < 100 by norm_num)).mp
  rw [← Real.rpow_mul (by norm_num),show (1.59:ℝ)*100 = 159 by norm_num]
  norm_num

theorem real_powers {x y : ℝ} (h : x < y) :
    upper (fun n => (n:ℝ)^x) ⊂ upper (fun n => (n:ℝ)^y) := by
  rw [strict_order,duality]
  refine ⟨⟨1,one_pos,1,fun n hn => ?_⟩,?_⟩
  · rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) h.le
  · rintro ⟨c,_,K,hk⟩
    have tend := (tendsto_rpow_atTop (sub_pos.mpr h)).comp tendsto_natCast_atTop_atTop
    obtain ⟨N,hn⟩ := Filter.eventually_atTop.mp (tend.eventually (Filter.eventually_gt_atTop c))
    let i := K+N+1
    have hi : (0:ℝ) < i := by unfold i; positivity
    have h₁ : c < (i:ℝ)^(y-x) := hn i (by unfold i; omega)
    have h₂ := mul_lt_mul_of_pos_right h₁ (Real.rpow_pos_of_pos hi x)
    rw [← Real.rpow_add hi,sub_add_cancel] at h₂
    exact h₂.not_ge (hk i (by unfold i; omega))

theorem rounded_exponent {t : Cost} (h : Theta t (fun n => (n:ℝ)^(Real.logb 2 3))) :
    O t (fun n => (n:ℝ)^(1.59:ℝ)) ∧ ¬Omega t (fun n => (n:ℝ)^(1.59:ℝ)) ∧
    ¬Theta t (fun n => (n:ℝ)^(1.59:ℝ)) := by
  obtain ⟨hu,hl⟩ := strict_order.mp (real_powers log_three)
  have notO := mt (fun p => duality.mpr (O.trans p h.1)) hl
  exact ⟨h.1.trans hu,fun p => notO (duality.mp p),fun p => notO p.2⟩

-- Problem 3.26. Scan n entries on even inputs and return immediately on odd ones.
def alternating (n : ℕ) : ℝ := if n%2 = 0 then n+1 else 1

theorem no_increasing_equivalent {f : Cost} (p : Increasing f) : ¬Theta alternating f := by
  obtain ⟨N,hn⟩ := p
  rintro ⟨⟨c,hc,M,hm⟩,d,_,K,hk⟩
  obtain ⟨n,h⟩ := exists_nat_gt (c*d+N+M+K)
  let i := n+N+M+K
  have ha := hm (2*i) (by unfold i; omega)
  have hb := hk (2*i+1) (by unfold i; omega)
  simp [alternating,show (2*i+1)%2 = 1 by omega] at ha hb
  have hi : (n:ℝ) ≤ i := by exact_mod_cast (show n ≤ i by unfold i; omega)
  linarith [mul_le_mul_of_nonneg_left ((hn _ (by unfold i; omega)
    (2*i+1) (show 2*i ≤ 2*i+1 by omega)).trans hb) hc.le, Nat.cast_nonneg (α := ℝ) N,
    Nat.cast_nonneg (α := ℝ) K,Nat.cast_nonneg (α := ℝ) M,Nat.cast_nonneg (α := ℝ) i]

-- Problem 3.30, cases 1 and 3. Even inputs agree with the constant reference.
theorem even_conditional :
    Given (Power 2) evenCost (fun _ => 1) ∧ Given (Power 2) (fun _ => 1) evenCost := by
  have hh (n : ℕ) (hn : 2 ≤ n) (p : Power 2 n) : evenCost n = 1 := by
    obtain ⟨k,rfl⟩ := p
    cases k with
    | zero => norm_num at hn
    | succ k => simp [evenCost,pow_succ']
  exact ⟨⟨1,one_pos,2,fun n hn p => by simp [hh n hn p]⟩,
    1,one_pos,2,fun n hn p => by simp [hh n hn p]⟩

theorem even_not_increasing : ¬Increasing evenCost := by
  rintro ⟨N,h⟩
  have := h (2*N) (by omega) (2*N+1) (by omega)
  norm_num [evenCost,show (2*N+1)%2 = 1 by omega] at this

theorem even_not_exact : ¬Theta evenCost (fun _ => 1) := by
  rintro ⟨_,c,_,N,h⟩
  have := h (2*N+1) (by omega)
  norm_num [evenCost,show (2*N+1)%2 = 1 by omega] at this

-- The third case instead needs f(2n) ≤ cf(n): the odd values are larger.
def uneven (n : ℕ) : ℝ := if n%2 = 0 then 1 else n+1

theorem uneven_scaling : O (fun n => uneven (2*n)) uneven := by
  refine ⟨1,one_pos,0,fun n _ => ?_⟩
  simp [uneven]
  split <;> simp

theorem uneven_conditional :
    Given (Power 2) uneven (fun _ => 1) ∧ Given (Power 2) (fun _ => 1) uneven := by
  have hh (n : ℕ) (hn : 2 ≤ n) (p : Power 2 n) : uneven n = 1 := by
    obtain ⟨k,rfl⟩ := p
    cases k with
    | zero => norm_num at hn
    | succ k => simp [uneven,pow_succ']
  exact ⟨⟨1,one_pos,2,fun n hn p => by simp [hh n hn p]⟩,
    1,one_pos,2,fun n hn p => by simp [hh n hn p]⟩

theorem uneven_failure : ¬Increasing uneven ∧ ¬Theta (fun _ => 1) uneven := by
  constructor
  · rintro ⟨N,h⟩
    have := h (2*N+1) (by omega) (2*(N+1)) (by omega)
    simp [uneven,show (2*N+1)%2 = 1 by omega] at this
    linarith [Nat.cast_nonneg (α := ℝ) N]
  · rintro ⟨_,c,_,N,h⟩
    obtain ⟨i,hi⟩ := exists_nat_gt (c+N)
    let k := N+i
    have := h (2*k+1) (by unfold k; omega)
    simp [uneven,show (2*k+1)%2 = 1 by omega] at this
    unfold k at this
    push_cast at this
    linarith [Nat.cast_nonneg (α := ℝ) N,Nat.cast_nonneg (α := ℝ) i]

-- Problem 3.31. Largest factorial no larger than n, with value 1 at n=0.
def factIndex (n : ℕ) := Nat.findGreatest (fun j => j.factorial ≤ n) n
def staircase (n : ℕ) : ℝ := (factIndex n).factorial

theorem index_le {n : ℕ} (hn : 1 ≤ n) : (factIndex n).factorial ≤ n :=
  Nat.findGreatest_spec (P := fun j => j.factorial ≤ n) hn (by simpa using hn)

theorem index_ge {m n : ℕ} (h : m.factorial ≤ n) : m ≤ factIndex n := by
  by_contra! h'
  exact Nat.findGreatest_is_greatest (P := fun j => j.factorial ≤ n)
    h' ((Nat.self_le_factorial m).trans h) h

theorem staircase_linear : Increasing staircase ∧ ∀ n : ℕ, staircase n ≤ (n:ℝ)+1 := by
  constructor
  · refine ⟨1,fun n hn m hm => ?_⟩
    have h := Nat.factorial_le (index_ge ((index_le hn).trans hm))
    unfold staircase
    exact_mod_cast h
  · intro n
    by_cases h : n = 0
    · subst n; norm_num [staircase, factIndex,Nat.findGreatest]
    · unfold staircase
      exact_mod_cast (index_le (by omega : 1 ≤ n)).trans (Nat.le_succ n)

theorem staircase_not_smooth : ¬Smooth staircase := by
  intro p
  obtain ⟨c,hc,N,hN⟩ := (p 2 (by decide)).2
  obtain ⟨j,hj⟩ := exists_nat_gt c
  let k := j+N+1
  let n := (k+1).factorial - 1
  have h₁ : k+1 ≤ (k+1).factorial := Nat.self_le_factorial _
  have h₂ : k ≤ n := by unfold n; omega
  have h₃ : N ≤ k := by unfold k; omega
  have h₄ : 1 ≤ k := by unfold k; omega
  have small : factIndex n ≤ k := by
    by_contra! h
    have h' := (Nat.factorial_le h).trans (index_le (h₄.trans h₂))
    change (k+1).factorial ≤ n at h'
    unfold n at h'; omega
  have large := index_ge (show (k+1).factorial ≤ 2*n by unfold n; omega)
  have left : ((k+1).factorial:ℝ) ≤ staircase (2*n) := by
    unfold staircase; exact_mod_cast Nat.factorial_le large
  have right : staircase n ≤ (k.factorial:ℝ) := by
    unfold staircase; exact_mod_cast Nat.factorial_le small
  have bad := (left.trans (hN _ (h₃.trans h₂))).trans
    (mul_le_mul_of_nonneg_left right hc.le)
  rw [Nat.factorial_succ,Nat.cast_mul] at bad
  have hb := (mul_le_mul_iff_left₀ (show (0:ℝ) < k.factorial by
    exact_mod_cast Nat.factorial_pos k)).mp bad
  have h : (j:ℝ) ≤ ((k+1:ℕ):ℝ) := by exact_mod_cast (show j ≤ k+1 by unfold k; omega)
  linarith

-- Problem 3.34. Shifting the size down by one preserves exact order.
def size : Cost := fun n => n
def previous : Cost := fun n => (n:ℝ)-1

theorem shift_equiv : Theta previous size := by
  refine ⟨⟨1,one_pos,0,fun n _ => ?_⟩,2,by norm_num,2,fun n hn => ?_⟩
  · unfold previous size; linarith
  · have hi : (2:ℝ) ≤ n := by exact_mod_cast hn
    unfold previous size; linarith

theorem add_shift :
    combine (· + ·) (exactOrder previous) (exactOrder size) = exactOrder size := by
  rw [same_exact.mpr shift_equiv]
  ext u
  constructor
  · rintro ⟨x,hx,y,hy,K,hk⟩
    obtain ⟨a,b,ha,hb,M,hm⟩ := sandwich.mp hx
    obtain ⟨c,d,hc,hd,N,hn⟩ := sandwich.mp hy
    refine sandwich.mpr ⟨a+c,b+d,by positivity,by positivity,M+N+K,fun i hi => ?_⟩
    rw [hk i (by omega)]
    obtain ⟨h₁,h₂⟩ := hm i (by omega)
    obtain ⟨h₃,h₄⟩ := hn i (by omega)
    constructor <;> linarith
  · intro h
    obtain ⟨a,b,ha,hb,M,hm⟩ := sandwich.mp h
    have hh : Theta (fun i => u i/2) size := by
      refine sandwich.mpr ⟨a/2,b/2,by positivity,by positivity,M,fun i hi => ?_⟩
      obtain ⟨h₁,h₂⟩ := hm i hi
      constructor <;> linarith
    exact ⟨_,hh,_,hh,0,fun i _ => by ring⟩

theorem subtraction_fails :
    combine (· - ·) (exactOrder size) (exactOrder previous) ≠ exactOrder size := by
  intro e
  have h : (fun _ => (0:ℝ)) ∈ exactOrder size := by
    rw [← e]
    exact ⟨size,Theta.refl size,size,shift_equiv.symm,0,fun i _ => by simp⟩
  obtain ⟨_,c,_,N,hN⟩ := h
  have := hN (N+1) (by omega)
  simp [size] at this
  linarith [Nat.cast_nonneg (α := ℝ) N]

-- Problem 3.35. In the book the exponent must be nonnegative.
def PolyExponent (f : Cost) := ∃ g : Cost, Nonneg g ∧ O g (fun _ => 1) ∧
  ∃ N, ∀ n ≥ N, f n = (n:ℝ)^(g n)

theorem bounded_but_not_power :
    O (fun _ => (1:ℝ)/2) (fun _ => 1) ∧ ¬PolyExponent (fun _ => 1/2) := by
  refine ⟨⟨1,one_pos,0,fun _ _ => by norm_num⟩,?_⟩
  rintro ⟨g,hg,_,N,h⟩
  have hp := Real.one_le_rpow (show (1:ℝ) ≤ ((N+1:ℕ):ℝ) by simp) (hg (N+1))
  linarith [h (N+1) (by omega)]

-- Problem 3.30, case 2. Round the exponent of an exponential down to
-- the preceding power of two. Both functions are monotone.
def expCost (n : ℕ) : ℝ := 2^n
def rounded (n : ℕ) : ℝ := 2^(2^(Nat.log 2 n):ℕ)

theorem monotone_exponentials : Increasing expCost ∧ Increasing rounded := by
  refine ⟨⟨1,fun i _ j hij => ?_⟩,1,fun i _ j hij => ?_⟩
  · exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hij
  · exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (Nat.pow_le_pow_right (by decide) (Nat.log_mono_right hij))

theorem rounded_conditional :
    Given (Power 2) rounded expCost ∧ Given (Power 2) expCost rounded := by
  constructor <;> refine ⟨1,one_pos,1,?_⟩ <;> rintro n _ ⟨k,rfl⟩ <;>
    simp [rounded,expCost,Nat.log_pow (by decide : 1 < 2)]

theorem exp_not_smooth : ¬SmoothAt 2 expCost :=
  fun p => exponential_counterexample.2 p.2

theorem rounded_failure : ¬Theta rounded expCost := by
  rintro ⟨_,c,_,K,hk⟩
  obtain ⟨i,hi⟩ := exists_nat_gt c
  let k := i+K
  have hp := Nat.lt_two_pow_self (n := k)
  let n := 2^k+k
  have hl : Nat.log 2 n = k := by
    apply Nat.log_eq_of_pow_le_of_lt_pow
    · unfold n; omega
    · rw [pow_succ]; unfold n; omega
  have hki : K ≤ k := by unfold k; omega
  have h := hk n (by unfold n; omega)
  unfold expCost rounded at h
  rw [hl,show n = 2^k+k by rfl,pow_add,mul_comm] at h
  have he := (mul_le_mul_iff_left₀ (show (0:ℝ)<2^(2^k:ℕ) by positivity)).mp h
  have hg : (i:ℝ) ≤ k := by exact_mod_cast (show i ≤ k by unfold k; omega)
  have ht : (k:ℝ) < 2^k := by exact_mod_cast hp
  linarith

end Algorithmics.Growth
