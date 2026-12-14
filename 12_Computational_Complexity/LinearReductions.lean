import Asymptotic
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-! # §12.4. Linear reductions

Algebraic encodings and time inequalities are separate. Block coefficients may
themselves be noncommutative square matrices. Multiplication counts do not model
roundoff or bit growth. -/
namespace Algorithmics.Reductions
open Growth Matrix

-- Definitions 12.4.1–3. P and Q collect available cost functions.
def Reduces (P Q : Set Cost) := ∀ u ∈ Q, ∃ t ∈ P, O t u

theorem reduces_trans {P Q R : Set Cost} (h : Reduces P Q) (k : Reduces Q R) :
    Reduces P R := by
  intro u hu
  obtain ⟨v,hv,hvu⟩ := k u hu
  obtain ⟨t,ht,htv⟩ := h v hv
  exact ⟨t,ht,htv.trans hvu⟩

def SmoothCost (t : Cost) := ∃ f, Smooth f ∧ Theta t f
def StrongQuadratic (f : Cost) := Increasing f ∧
  ∃ N, ∀ n ≥ N, ∀ a : ℕ, 1 ≤ a → (a:ℝ)^2 * f n ≤ f (a*n)

-- Problem 12.23. The proof uses a fixed positive base m and the last
-- multiple of m below n.
theorem quadratic_of_strong {f : Cost} (h : StrongQuadratic f) (p : ∀ i ≥ 1, 0 < f i) :
    O (fun n => (n:ℝ)^2) f := by
  obtain ⟨⟨N,hn⟩,K,hk⟩ := h
  let m := N+K+1
  have hm : 1 ≤ m := by unfold m; omega
  have hp := p m hm
  refine ⟨(f m)⁻¹ * (2*(m:ℝ))^2,by positivity,m,fun n hmn => ?_⟩
  let a := n/m
  have ha : 1 ≤ a := Nat.div_pos hmn hm
  have ham : a*m ≤ n := Nat.div_mul_le_self _ _
  have ham' : m ≤ a*m := Nat.le_mul_of_pos_left _ ha
  have h₁ := (hk m (by unfold m; omega) a ha).trans
    (hn (a*m) (by unfold m at *; omega) n ham)
  have h₂ : (n:ℝ) ≤ 2*m*a := by
    have hh := Nat.mod_add_div n m
    have hlt := Nat.mod_lt n hm
    have he : m*a = a*m := Nat.mul_comm m a
    have h : n ≤ 2*m*a := by
      rw [mul_assoc]
      unfold a at *
      omega
    exact_mod_cast h
  dsimp only
  rw [mul_assoc,le_inv_mul_iff₀ hp]
  calc
    _ ≤ f m * (2*(m:ℝ)*a)^2 := mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h₂ _) hp.le
    _ = (2*(m:ℝ))^2 * ((a:ℝ)^2 * f m) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)

-- Theorem 12.4.4. Integer arithmetic is exact, including the final division.
theorem multiplication_by_squares (x y : ℤ) :
    ((x+y)^2 - (x-y)^2)/4 = x*y := by
  rw [show (x+y)^2 - (x-y)^2 = x*y*4 by ring]
  omega

theorem next_size {t : Cost} (hs : SmoothCost t) : O (fun n => t (n+1)) t := by
  obtain ⟨f,s,⟨a,ha,M,hm⟩,hft⟩ := hs
  obtain ⟨⟨N,hn⟩,c,hc,K,hk⟩ := s 2 (by decide)
  refine O.trans (g := f) ⟨a*c,mul_pos ha hc,M+N+K+1,fun i hi => ?_⟩ hft
  rw [mul_assoc]
  exact (hm _ (by omega)).trans (mul_le_mul_of_nonneg_left
    ((hn _ (by omega) _ (show i+1 ≤ 2*i by omega)).trans (hk _ (by omega))) ha.le)

theorem square_equivalence {s m overhead : Cost} {c : ℝ} (smooth : SmoothCost s)
    (one : ∀ n, s n ≤ m n + c) (two : ∀ n, m n ≤ s (n+1)+s n+overhead n)
    (hm : O (fun n => (n:ℝ)) m) (hs : O (fun n => (n:ℝ)) s)
    (hl : O overhead (fun n => (n:ℝ))) : Theta s m := by
  obtain ⟨a,ha,M,hM⟩ := hm
  obtain ⟨k,hk⟩ := exists_nat_gt c
  obtain ⟨d,hd,N,hN⟩ := hl.trans hs
  obtain ⟨b,hb,K,hK⟩ := next_size smooth
  refine ⟨⟨1+a,by positivity,M+k,fun i hi => ?_⟩,b+1+d,by positivity,K+N,fun i hi => ?_⟩
  · have h : (k:ℝ) ≤ i := by exact_mod_cast (show k ≤ i by omega)
    linarith [one i,hM i (by omega)]
  · linarith [two i,hN i (by omega),hK i (by omega)]

-- Common cost argument for Theorems 12.4.6–8.
theorem block_overhead {t prep : Cost} {r : ℕ} (hr : 2 ≤ r)
    (hs : Smooth t) (hq : O (fun n => (n:ℝ)^2) t) (hp : O prep (fun n => (n:ℝ)^2)) :
    O (fun n => prep n + t (r*n)) t := by
  obtain ⟨a,ha,M,hm⟩ := hp.trans hq
  obtain ⟨b,hb,N,hn⟩ := (hs r hr).2
  exact ⟨a+b,by positivity,M+N,fun n hi => by linarith [hm n (by omega),hn n (by omega)]⟩

section Blocks
variable {R : Type} [Ring R]

-- Theorem 12.4.6. Index the three block rows and columns by Fin 3.
def leftUpper (A : R) : Matrix (Fin 3) (Fin 3) R := !![0,A,0; 0,0,0; 0,0,0]
def rightUpper (B : R) : Matrix (Fin 3) (Fin 3) R := !![0,0,0; 0,0,B; 0,0,0]

theorem triangular_product (A B : R) :
    leftUpper A * rightUpper B = !![0,0,A*B; 0,0,0; 0,0,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_succ,leftUpper,rightUpper]

-- Theorem 12.4.7. Actual transpose on each block.
variable {ι : Type} [Fintype ι]
def symmetricLift (A : Matrix ι ι R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R :=
  fromBlocks 0 A A.transpose 0

omit [Fintype ι] in
theorem symmetricLift_symmetric (A : Matrix ι ι R) :
    (symmetricLift A).transpose = symmetricLift A := by
  simp [symmetricLift,fromBlocks_transpose]

theorem symmetric_product (A B : Matrix ι ι R) :
    (symmetricLift A * symmetricLift B.transpose).toBlocks₁₁ = A*B := by
  simp [symmetricLift,fromBlocks_multiply]

-- Theorem 12.4.8. The inverse contains A*B in its top-right corner.
def unitUpper (A B : R) : Matrix (Fin 3) (Fin 3) R := !![1,A,0; 0,1,B; 0,0,1]
def upperInverse (A B : R) : Matrix (Fin 3) (Fin 3) R := !![1,-A,A*B; 0,1,-B; 0,0,1]

theorem inverse_product (A B : R) :
    unitUpper A B * upperInverse A B = 1 ∧ upperInverse A B * unitUpper A B = 1 ∧
    upperInverse A B 0 2 = A*B := by
  refine ⟨?_,?_,rfl⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Fin.sum_univ_succ,unitUpper,upperInverse]

-- Lemma 12.4.9. Pad with an identity of any required size.
variable [DecidableEq ι] {κ : Type} [DecidableEq κ] [Fintype κ]
def pad (κ : Type) [DecidableEq κ] (A : Matrix ι ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks A 0 0 1

theorem pad_inverse {A F : Matrix ι ι R} (h : A*F = 1) :
    pad κ A * pad κ F = 1 ∧ (pad κ F).toBlocks₁₁ = F := by
  simp [pad,fromBlocks_multiply,h,fromBlocks_one]

-- Lemma 12.4.10. Recursive triangular inversion uses two block products.
theorem inverse_blocks {B D F H : Matrix ι ι R} (C : Matrix ι ι R)
    (hb : B*F = 1) (hd : D*H = 1) :
    fromBlocks B C 0 D * fromBlocks F (-(F*C*H)) 0 H = 1 := by
  have he : B*(F*C*H) = C*H := by rw [← mul_assoc,← mul_assoc,hb,one_mul]
  simp [fromBlocks_multiply,hb,hd,he,fromBlocks_one]

end Blocks

-- (12.2). I and T are indexed by the exponent of two. This induction also
-- applies when T i denotes the multiplication cost one level lower.
theorem recursive_inverse_bound {I T : Cost} {d : ℝ} (hd : 0 < d)
    (tp : ∀ i, 0 < T i) (growth : ∃ K, ∀ i ≥ K, 4*T i ≤ T (i+1))
    (step : ∃ M, ∀ i ≥ M, I (i+1) ≤ 2*I i + d*T (i+1)) : O I T := by
  obtain ⟨K,hk⟩ := growth
  obtain ⟨M,hm⟩ := step
  let N := K+M
  let u := max (I N/T N) (2*d)
  have hu : 2*d ≤ u := le_max_right _ _
  have hp : 0 < u := by linarith
  refine ⟨u,hp,N,fun i hi => ?_⟩
  induction i, hi using Nat.le_induction with
  | base => exact (div_le_iff₀ (tp _)).mp (le_max_left _ _)
  | succ i hi ih =>
    unfold N at hi
    linarith [hm i (by omega),mul_le_mul_of_nonneg_left (hk i (by omega)) hp.le,
      mul_le_mul_of_nonneg_right hu (tp (i+1)).le]

-- Theorem 12.4.11. With the sharper half-size estimate, padding uses
-- eventual monotonicity alone. Pick a power m with m ≤ n < 2m.
theorem padding_bound {I T A : Cost} (mono : Increasing T)
    (recur : O (fun k => I (2^(k+1))) (fun k => T (2^k)))
    (prep : O (fun n => (n:ℝ)^2) T) {c : ℝ} (hc : 0 ≤ c)
    (padded : ∀ n ≥ 1, ∀ k : ℕ, 2^k ≤ n → n < 2^(k+1) →
      A n ≤ I (2^(k+1)) + c*(n:ℝ)^2) : O A T := by
  obtain ⟨M,hm⟩ := mono
  obtain ⟨a,ha,K,hk⟩ := recur
  obtain ⟨b,hb,N,hn⟩ := prep
  refine ⟨a+c*b,by positivity,2^(M+K)+N,fun n h => ?_⟩
  have h₀ : 0 < n := by have := Nat.two_pow_pos (M+K); omega
  let k := Nat.log 2 n
  have h₁ : M+K ≤ k := Nat.le_log_of_pow_le (by decide) (by omega)
  have h₂ : M ≤ 2^k := by have := Nat.lt_two_pow_self (n := k); omega
  have h₃ : 2^k ≤ n := Nat.pow_log_le_self _ h₀.ne'
  have h₄ : n < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  linarith [padded n h₀ k h₃ h₄,hk k (by omega),
    mul_le_mul_of_nonneg_left (hm _ h₂ _ h₃) ha.le,
    mul_le_mul_of_nonneg_left (hn n (Nat.le_trans (Nat.le_add_left _ _) h)) hc]

-- Theorem 12.4.13. Encode a finite Boolean matrix by zeros and ones.
def incidence {ι : Type} (f : ι → ι → Bool) : Matrix ι ι ℕ :=
  Matrix.of fun i j => if f i j then 1 else 0

theorem boolean_product {ι : Type} [Fintype ι] (f g : ι → ι → Bool) (i j : ι) :
    0 < (incidence f * incidence g) i j ↔ ∃ k, f i k = true ∧ g k j = true := by
  rw [Matrix.mul_apply,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [Finset.mem_univ,true_and]
  apply exists_congr
  intro k
  cases hf : f i k <;> cases hg : g k j <;> simp [incidence,hf,hg]

end Algorithmics.Reductions
