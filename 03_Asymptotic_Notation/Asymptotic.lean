import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorial.Basic

/-! # Chapter 3. Asymptotic notation

Bounds have explicit witnesses. Costs are real-valued to allow signed intermediate
expressions. Assumptions of nonnegativity are stated where a rule needs them.
The book's one-sided inequalities are used throughout, without absolute values.
-/
namespace Algorithmics.Growth

abbrev Cost := ℕ → ℝ
def Nonneg (f : Cost) := ∀ n, 0 ≤ f n

-- §§3.1–3.3. As usual the measured function is the first argument.
def O (t f : Cost) := ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n ≥ N, t n ≤ c * f n
def Omega (t f : Cost) := ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N, d * f n ≤ t n
def Theta (t f : Cost) := O t f ∧ O f t

variable {f g h t : Cost}

theorem duality : Omega t f ↔ O f t := by
  constructor
  · rintro ⟨d,hd,N,hN⟩
    exact ⟨d⁻¹, inv_pos.mpr hd, N, fun n hn => (le_inv_mul_iff₀ hd).mpr (hN n hn)⟩
  · rintro ⟨c,hc,N,hN⟩
    exact ⟨c⁻¹, inv_pos.mpr hc, N, fun n hn => (inv_mul_le_iff₀ hc).mpr (hN n hn)⟩

theorem sandwich : Theta t f ↔
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∃ N : ℕ, ∀ n ≥ N, d*f n ≤ t n ∧ t n ≤ c*f n := by
  rw [Theta, ← duality (t := t) (f := f)]
  constructor
  · rintro ⟨⟨c,hc,M,hm⟩,d,hd,N,hn⟩
    exact ⟨c,d,hc,hd,max M N,fun n h' => ⟨hn n (by omega), hm n (by omega)⟩⟩
  · rintro ⟨c,d,hc,hd,N,hN⟩
    exact ⟨⟨c,hc,N,fun n hn => (hN n hn).2⟩,d,hd,N,fun n hn => (hN n hn).1⟩

-- Problems 3.4, 3.9–10, 3.12 and 3.18.
theorem constant_order : O t (fun _ => 1) ↔
    ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n ≥ N, t n ≤ c := by simp [O]

theorem constant_exact : Theta t (fun _ => 1) ↔
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∃ N, ∀ n ≥ N, d ≤ t n ∧ t n ≤ c := by simp [sandwich]

theorem O.refl (f : Cost) : O f f := ⟨1,one_pos,0,fun _ _ => by simp⟩

theorem O.trans (h₁ : O f g) (h₂ : O g h) : O f h := by
  obtain ⟨a,ha,M,hM⟩ := h₁
  obtain ⟨b,hb,N,hN⟩ := h₂
  refine ⟨a*b,mul_pos ha hb,max M N,fun n hn => ?_⟩
  rw [mul_assoc]
  exact (hM n (by omega)).trans (mul_le_mul_of_nonneg_left (hN n (by omega)) ha.le)

theorem Omega.refl (f : Cost) : Omega f f := duality.mpr (O.refl f)
theorem Omega.trans (h₁ : Omega f g) (h₂ : Omega g h) : Omega f h :=
  duality.mpr ((duality.mp h₂).trans (duality.mp h₁))
theorem Theta.refl (f : Cost) : Theta f f := ⟨O.refl f, O.refl f⟩
theorem Theta.symm (p : Theta f g) : Theta g f := ⟨p.2,p.1⟩
theorem Theta.trans (p : Theta f g) (q : Theta g h) : Theta f h :=
  ⟨p.1.trans q.1, q.2.trans p.2⟩

-- Problems 3.19–20. Equality and strict inclusion of the corresponding sets.
def upper (f : Cost) : Set Cost := {u | O u f}
def exactOrder (f : Cost) : Set Cost := {u | Theta u f}

theorem inclusion : upper f ⊆ upper g ↔ O f g :=
  ⟨fun p => p (O.refl f),fun p _ q => O.trans q p⟩

theorem same_order : upper f = upper g ↔ Theta f g := by
  rw [Set.Subset.antisymm_iff, inclusion, inclusion, Theta]

theorem same_exact : exactOrder f = exactOrder g ↔ Theta f g := by
  constructor
  · intro p
    have q : f ∈ exactOrder f := Theta.refl f
    rw [p] at q
    exact q
  · intro p
    exact Set.ext fun _ => ⟨fun q => Theta.trans q p,fun q => Theta.trans q p.symm⟩

theorem strict_order : upper f ⊂ upper g ↔ O f g ∧ ¬Omega f g := by
  rw [duality, Set.ssubset_def, inclusion, inclusion]

-- Generalized threshold rule. Lower the threshold one value at a time.
theorem threshold (p : O t f) {m : ℕ} (fp : ∀ i ≥ m, 0 < f i) :
    ∃ c : ℝ, 0 < c ∧ ∀ i ≥ m, t i ≤ c*f i := by
  obtain ⟨c,hc,N,hN⟩ := p
  have aux : ∀ k : ℕ, (∃ d : ℝ, 0 < d ∧ ∀ i ≥ m+k, t i ≤ d*f i) →
      ∃ d : ℝ, 0 < d ∧ ∀ i ≥ m, t i ≤ d*f i := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      rintro ⟨d,hd,hd'⟩
      apply ih
      set r := t (m+k)/f (m+k)
      refine ⟨max d r,lt_max_of_lt_left hd,fun i hi => ?_⟩
      by_cases e : i = m+k
      · subst i; exact (div_le_iff₀ (fp _ (by omega))).mp (le_max_right d r)
      · exact (hd' i (by omega)).trans (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (fp _ (by omega)).le)
  exact aux N ⟨c,hc,fun i hi => hN i (by omega)⟩

theorem maximum_rule (hf : Nonneg f) (hg : Nonneg g) :
    upper (fun n => f n + g n) = upper (fun n => max (f n) (g n)) := by
  apply same_order.mpr
  refine ⟨⟨2,by norm_num,0,fun i _ => ?_⟩,1,one_pos,0,fun i _ => ?_⟩
  · linarith [le_max_left (f i) (g i),le_max_right (f i) (g i)]
  · rw [one_mul]; exact max_le (by linarith [hg i]) (by linarith [hf i])

-- Problem 3.16. The constant depends only on the fixed length of the list.
def sumCosts : List Cost → Cost
  | [] => fun _ => 0
  | u::us => fun n => u n + sumCosts us n

def maxCosts : List Cost → Cost
  | [] => fun _ => 0
  | u::us => fun n => max (u n) (maxCosts us n)

theorem finite_maximum (us : List Cost) (hu : ∀ u ∈ us, Nonneg u) :
    Theta (sumCosts us) (maxCosts us) := by
  have aux : ∀ i, 0 ≤ maxCosts us i ∧ maxCosts us i ≤ sumCosts us i ∧
      sumCosts us i ≤ ((us.length:ℝ)+1)*maxCosts us i := by
    intro i
    induction us with
    | nil => simp [maxCosts, sumCosts]
    | cons u us ih =>
      obtain ⟨ha,hb,hc⟩ := ih (fun v hv => hu v (by simp [hv]))
      have hd := hu u (by simp) i
      simp only [maxCosts, sumCosts, List.length_cons, Nat.cast_add, Nat.cast_one]
      have he := le_max_left (u i) (maxCosts us i)
      have hh := le_max_right (u i) (maxCosts us i)
      refine ⟨hd.trans he, max_le (by linarith) (by linarith), ?_⟩
      linarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ (us.length:ℝ)+1 by positivity)]
  exact ⟨⟨us.length+1,by positivity,0,fun i _ => (aux i).2.2⟩,
    1,one_pos,0,fun i _ => by simpa using (aux i).2.1⟩

-- Limit rule in epsilon form. Positivity avoids division by zero on the tail.
def RatioLimit (f g : Cost) (L : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ N, ∀ i ≥ N, L-ε < f i / g i ∧ f i / g i < L+ε

theorem limit_pos {L : ℝ} (hl : 0 < L) (lim : RatioLimit f g L)
    (hg : ∀ i, 0 < g i) : Theta f g := by
  obtain ⟨N,hN⟩ := lim (L/2) (by positivity)
  refine sandwich.mpr ⟨L+L/2,L-L/2,by positivity,by linarith,N,fun i hi => ?_⟩
  exact ⟨((lt_div_iff₀ (hg i)).mp (hN i hi).1).le,
    ((div_lt_iff₀ (hg i)).mp (hN i hi).2).le⟩

theorem limit_zero (lim : RatioLimit f g 0) (hg : ∀ i, 0 < g i) :
    O f g ∧ ¬O g f := by
  obtain ⟨N,hN⟩ := lim 1 one_pos
  refine ⟨⟨1,one_pos,N,fun i hi => ?_⟩,?_⟩
  · simpa using ((div_lt_iff₀ (hg i)).mp (hN i hi).2).le
  · rintro ⟨c,hc,M,hM⟩
    obtain ⟨k,hk⟩ := lim c⁻¹ (inv_pos.mpr hc)
    let i := max k M
    have h₁ := (inv_mul_le_iff₀ hc).mpr (hM i (le_max_right _ _))
    have h₂ := (div_lt_iff₀ (hg i)).mp (hk i (le_max_left _ _)).2
    rw [zero_add] at h₂
    exact h₂.not_ge h₁

theorem limit_infinite (lim : ∀ c : ℝ, 0 < c → ∃ N, ∀ i ≥ N, c < f i/g i)
    (hg : ∀ i, 0 < g i) : Omega f g ∧ ¬O f g := by
  obtain ⟨N,hN⟩ := lim 1 one_pos
  refine ⟨⟨1,one_pos,N,fun i hi => ((lt_div_iff₀ (hg i)).mp (hN i hi)).le⟩,?_⟩
  rintro ⟨c,hc,M,hM⟩
  obtain ⟨K,hK⟩ := lim c hc
  exact ((lt_div_iff₀ (hg _)).mp (hK (max K M) (le_max_left _ _))).not_ge
    (hM _ (le_max_right _ _))

-- §3.3, Problem 3.23. A discrete rectangle estimate improves the lower
-- constant to 1/(k+1) by telescoping consecutive powers.
def powerSum (k : ℕ) : Cost
  | 0 => 0
  | n+1 => powerSum k n + ((n:ℝ)+1)^k

theorem power_gap (k n : ℕ) :
    ((n:ℝ)+1)^(k+1) ≤ n^(k+1) + (k+1:ℝ)*((n:ℝ)+1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right ih (show (0:ℝ) ≤ n+1 by positivity)
    have h' := pow_le_pow_left₀ (show (0:ℝ) ≤ n by positivity)
      (show (n:ℝ) ≤ n+1 by linarith) (k+1)
    push_cast
    rw [pow_succ _ (k+1),pow_succ (n:ℝ) (k+1)]
    rw [pow_succ _ k] at h' h ⊢
    simp only [pow_succ _ k] at h' h ⊢
    linarith

theorem powerSum_bounds (k n : ℕ) :
    (n:ℝ)^(k+1) ≤ (k+1:ℝ)*powerSum k n ∧ powerSum k n ≤ (n:ℝ)^(k+1) := by
  induction n with
  | zero => simp [powerSum]
  | succ n ih =>
    rw [powerSum, Nat.cast_succ]
    constructor
    · linarith [power_gap k n]
    · have h := pow_le_pow_left₀ (show (0:ℝ) ≤ n by positivity)
        (show (n:ℝ) ≤ n+1 by linarith) k
      have hh := ih.2
      rw [pow_succ] at hh ⊢
      linarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n)]

theorem powerSum_order (k : ℕ) : Theta (powerSum k) (fun n => (n:ℝ)^(k+1)) :=
  ⟨⟨1,one_pos,0,fun i _ => by simpa using (powerSum_bounds k i).2⟩,
    k+1,by positivity,0,fun i _ => (powerSum_bounds k i).1⟩

-- §3.4. Conditional bounds and the smoothness rule.
def Given (p : ℕ → Prop) (t f : Cost) :=
  ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ n ≥ N, p n → t n ≤ c * f n
def Power (b n : ℕ) := ∃ k : ℕ, n = b^k
def Increasing (f : Cost) := ∃ N, ∀ n ≥ N, ∀ m ≥ n, f n ≤ f m
def SmoothAt (b : ℕ) (f : Cost) := Increasing f ∧ O (fun n => f (b*n)) f
def Smooth (f : Cost) := ∀ b : ℕ, 2 ≤ b → SmoothAt b f

-- Problem 3.25.
theorem increasing_of_step {N : ℕ} (p : ∀ i ≥ N, f i ≤ f (i+1)) : Increasing f := by
  refine ⟨N,fun n hn m hm => ?_⟩
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact ih.trans (p m (by omega))

-- Problem 3.27.
theorem scale_iterate {b N n : ℕ} {c : ℝ} (hb : 1 < b) (hc : 0 < c)
    (step : ∀ i ≥ N, f (b*i) ≤ c*f i) (hn : N ≤ n) (k : ℕ) :
    f (b^k*n) ≤ c^k*f n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',pow_succ',mul_assoc,mul_assoc]
    exact (step _ (hn.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by omega))))).trans
      (mul_le_mul_of_nonneg_left ih hc.le)

theorem one_base_suffices {b : ℕ} (hb : 1 < b) (h : SmoothAt b f) : Smooth f := by
  intro a ha
  refine ⟨h.1,?_⟩
  obtain ⟨⟨M,hm⟩,c,hc,N,hN⟩ := h
  refine ⟨c^a,pow_pos hc _,max M N,fun n hn => ?_⟩
  have ha' := Nat.lt_pow_self (n := a) hb
  exact (hm (a*n) ((show M ≤ n by omega).trans (Nat.le_mul_of_pos_left _ (by omega)))
    _ (Nat.mul_le_mul_right n ha'.le)).trans (scale_iterate hb hc hN (by omega) a)

private theorem bracket {b n M : ℕ} (hb : 1 < b) (hn : max 1 (b*M) ≤ n) :
    ∃ m, M ≤ m ∧ m ≤ n ∧ n ≤ b*m ∧ Power b m ∧ Power b (b*m) := by
  let k := Nat.log b n
  have ht := Nat.lt_pow_succ_log_self hb n
  rw [pow_succ'] at ht
  exact ⟨b^k,(Nat.lt_of_mul_lt_mul_left ((show b*M ≤ n by omega).trans_lt ht)).le,
    Nat.pow_log_le_self _ (by omega),ht.le,⟨k,rfl⟩,⟨k+1,(pow_succ' b k).symm⟩⟩

theorem smooth_upper {b : ℕ} (hb : 1 < b) (hf : SmoothAt b f)
    (ht : Increasing t) (cond : Given (Power b) t f) : O t f := by
  obtain ⟨⟨M,hm⟩,c,hc,N,hN⟩ := hf
  obtain ⟨K,hK⟩ := ht
  obtain ⟨a,ha,L,hL⟩ := cond
  refine ⟨a*c,mul_pos ha hc,max 1 (b*(M+N+K+L)),fun n hn => ?_⟩
  obtain ⟨m,hm₁,hm₂,hm₃,_,hpow⟩ := bracket hb hn
  calc
    t n ≤ t (b*m) := hK _ (by omega) _ hm₃
    _ ≤ a*f (b*m) := hL _ (by omega) hpow
    _ ≤ a*(c*f m) := mul_le_mul_of_nonneg_left (hN m (by omega)) ha.le
    _ ≤ a*c*f n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hm _ (by omega) _ hm₂) (mul_pos ha hc).le

-- Problem 3.29. The lower estimate is independent of the upper one.
theorem smooth_lower {b : ℕ} (hb : 1 < b) (hf : SmoothAt b f)
    (ht : Increasing t) (cond : Given (Power b) f t) : O f t := by
  obtain ⟨⟨M,hm⟩,c,hc,N,hN⟩ := hf
  obtain ⟨K,hK⟩ := ht
  obtain ⟨a,ha,L,hL⟩ := cond
  refine ⟨c*a,mul_pos hc ha,max 1 (b*(M+N+K+L)),fun n hn => ?_⟩
  obtain ⟨m,hm₁,hm₂,hm₃,hpow,_⟩ := bracket hb hn
  calc
    f n ≤ f (b*m) := hm _ (by omega) _ hm₃
    _ ≤ c*f m := hN _ (by omega)
    _ ≤ c*(a*t m) := mul_le_mul_of_nonneg_left (hL _ (by omega) hpow) hc.le
    _ ≤ c*a*t n := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hK _ (by omega) _ hm₂) (mul_pos hc ha).le

theorem smooth_rule {b : ℕ} (hb : 1 < b) (hf : SmoothAt b f) (ht : Increasing t)
    (hu : Given (Power b) t f) (hl : Given (Power b) f t) : Theta t f :=
  ⟨smooth_upper hb hf ht hu,smooth_lower hb hf ht hl⟩

theorem monomial_smooth (k : ℕ) : Smooth (fun n => (n:ℝ)^k) := by
  intro b hb
  refine ⟨⟨0,fun n _ m hm => pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) k⟩,
    (b:ℝ)^k,by positivity,0,fun i _ => ?_⟩
  simp [mul_pow]

-- (3.2) with ceiling division; the zero argument never enters the proof.
def CeilingRec (a b : ℝ) (t : Cost) := t 1 = a ∧
  ∀ n ≥ 2, t n = 4*t ((n+1)/2) + b*n

-- Problem 3.28.
theorem ceiling_increasing {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : CeilingRec a b t) : Increasing t := by
  apply increasing_of_step (N := 1)
  intro n hn
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · subst n
      rw [p.2 (1+1) (by decide),show (1+1+1)/2 = (1:ℕ) by decide,p.1]
      norm_num; linarith
    · rw [p.2 n (by omega),p.2 (n+1) (by omega), Nat.cast_succ]
      have hh : t ((n+1)/2) ≤ t ((n+1+1)/2) := by
        by_cases e : (n+1)/2 = (n+1+1)/2
        · rw [e]
        · rw [show (n+1+1)/2 = (n+1)/2+1 by omega]
          exact ih _ (by omega) (by omega)
      linarith

theorem ceiling_powers {a b : ℝ} (p : CeilingRec a b t) (k : ℕ) :
    t (2^k) = (a+b)*((2:ℝ)^k)^2 - b*2^k := by
  induction k with
  | zero => simp [p.1]
  | succ k ih =>
    have h := Nat.two_pow_pos k
    rw [pow_succ,p.2 _ (by omega),show (2^k*2+1)/2 = 2^k by omega,ih]
    push_cast; ring

-- (3.3) and its unconditional conclusion.
theorem ceiling_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : CeilingRec a b t) : Theta t (fun n => (n:ℝ)^2) := by
  apply smooth_rule (b := 2) (by decide) (monomial_smooth 2 2 (by decide))
    (ceiling_increasing ha hb p)
  · refine ⟨a+b,by positivity,1,?_⟩
    rintro n hn ⟨k,rfl⟩
    rw [ceiling_powers p]; push_cast; exact sub_le_self _ (by positivity)
  · refine ⟨a⁻¹,inv_pos.mpr ha,1,?_⟩
    rintro n hn ⟨k,rfl⟩
    rw [le_inv_mul_iff₀ ha,ceiling_powers p]
    push_cast
    have h : (1:ℝ) ≤ 2^k := by exact_mod_cast hn
    linarith [mul_nonneg hb.le (show 0 ≤ ((2:ℝ)^k)^2-2^k by nlinarith)]

-- §3.5 and Problem 3.32. Both coordinates must exceed the threshold.
def O₂ (f g : ℕ → ℕ → ℝ) := ∃ c : ℝ, 0 < c ∧ ∃ N, ∀ m ≥ N, ∀ n ≥ N, f m n ≤ c*g m n

def axis (m n : ℕ) : ℝ := if m = 0 then n+1 else 1

theorem no_pair_threshold : O₂ axis (fun _ _ => 1) ∧
    ¬∃ c : ℝ, ∀ m n, axis m n ≤ c*1 := by
  refine ⟨⟨1,one_pos,1,fun m hm n _ => by simp [axis,show m ≠ 0 by omega]⟩,?_⟩
  rintro ⟨c,hc⟩
  obtain ⟨n,hn⟩ := exists_nat_gt c
  have := hc 0 n
  simp [axis] at this; linarith

-- §3.6. A pointwise operation on classes only needs to agree eventually.
def combine (op : ℝ → ℝ → ℝ) (X Y : Set Cost) : Set Cost :=
  {u | ∃ x ∈ X, ∃ y ∈ Y, ∃ N, ∀ n ≥ N, u n = op (x n) (y n)}

-- Problem 3.33. Clipping the first summand to the available budget constructs
-- a decomposition of every function below the sum.
theorem class_add (hf : Nonneg f) (hg : Nonneg g) :
    combine (· + ·) (upper f) (upper g) = upper (fun n => f n + g n) := by
  ext u
  constructor
  · rintro ⟨x,⟨a,ha,M,hM⟩,y,⟨b,hb,N,hN⟩,K,hK⟩
    refine ⟨a+b,by positivity,M+N+K,fun n hn => ?_⟩
    rw [hK n (by omega)]
    linarith [hM n (by omega),hN n (by omega),mul_nonneg ha.le (hg n),mul_nonneg hb.le (hf n)]
  · rintro ⟨c,hc,N,hN⟩
    let x := fun n => min (u n) (c*f n)
    refine ⟨x,⟨c,hc,N,fun i _ => min_le_right _ _⟩,fun i => u i-x i,
      ⟨c,hc,N,fun i hi => ?_⟩,N,fun i _ => ?_⟩
    · have h₁ := hN i hi
      have h₂ := mul_nonneg hc.le (hg i)
      dsimp [x]
      rcases le_total (u i) (c*f i) with h|h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · ring

theorem class_max (hf : Nonneg f) (hg : Nonneg g) :
    combine max (upper f) (upper g) = upper (fun n => max (f n) (g n)) := by
  ext u
  constructor
  · rintro ⟨x,⟨a,ha,M,hM⟩,y,⟨b,hb,N,hN⟩,K,hK⟩
    refine ⟨a+b,by positivity,M+N+K,fun n hn => ?_⟩
    rw [hK n (by omega)]
    exact max_le ((hM n (by omega)).trans (mul_le_mul (by linarith) (le_max_left _ _)
      (hf n) (by positivity))) ((hN n (by omega)).trans (mul_le_mul (by linarith)
      (le_max_right _ _) (hg n) (by positivity)))
  · rintro ⟨c,hc,N,hN⟩
    refine ⟨fun i => min (u i) (c*f i),⟨c,hc,N,fun _ _ => min_le_right _ _⟩,
      fun i => min (u i) (c*g i),⟨c,hc,N,fun _ _ => min_le_right _ _⟩,N,fun i hi => ?_⟩
    have hu := hN i hi
    rw [mul_max_of_nonneg _ _ hc.le] at hu
    apply le_antisymm
    · rcases le_max_iff.mp hu with h|h
      · exact le_max_of_le_left (le_min le_rfl h)
      · exact le_max_of_le_right (le_min le_rfl h)
    · exact max_le (min_le_left _ _) (min_le_left _ _)

-- Examples and additional problems.
theorem opening_example :
    O (fun n => 27*(n:ℝ)^2 + 355*n/113 + 12) (fun n => (n:ℝ)^2) := by
  refine ⟨28,by norm_num,6,fun n hn => ?_⟩
  have hh : (6:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

-- Problem 3.1. All durations in microseconds.
theorem microseconds :
    O (fun n => 3000000-18000*(n:ℝ)+27*n^2) (fun n => (n:ℝ)^2) := by
  refine ⟨27,by norm_num,167,fun n hn => ?_⟩
  have hh : (167:ℝ) ≤ n := by exact_mod_cast hn
  linarith

-- Problems 3.2 and 3.3. The second implementation is faster at every size.
theorem loose_bounds :
    O (fun _ => 2) (fun n => (n:ℝ)^2) ∧ O (fun _ => 1) (fun n => (n:ℝ)^3) ∧
    ∀ _n : ℕ, (1:ℝ) < 2 := by
  refine ⟨⟨2,by norm_num,1,fun i hi => ?_⟩,⟨1,one_pos,1,fun i hi => ?_⟩,fun _ => by norm_num⟩
  · have hh : (1:ℝ) ≤ i := by exact_mod_cast hi
    nlinarith
  · simpa using one_le_pow₀ (show (1:ℝ) ≤ i by exact_mod_cast hi) (n := 3)

-- Problems 3.5, 3.14–15 and 3.17. A constant cannot depend on n.
theorem successive_powers (k : ℕ) :
    upper (fun n => (n:ℝ)^k) ⊂ upper (fun n => (n:ℝ)^(k+1)) := by
  rw [strict_order,duality]
  refine ⟨⟨1,one_pos,1,fun i hi => ?_⟩,?_⟩
  · have hh : (1:ℝ) ≤ i := by exact_mod_cast hi
    dsimp only
    rw [one_mul,pow_succ]
    exact le_mul_of_one_le_right (by positivity) hh
  · rintro ⟨c,hc,N,hN⟩
    obtain ⟨i,hi⟩ := exists_nat_gt (c+N)
    have hg : (N:ℝ) < i := by linarith
    have hu := hN i (Nat.cast_lt.mp hg).le
    dsimp only at hu; rw [pow_succ'] at hu
    have hip : (0:ℝ) < i := by linarith [Nat.cast_nonneg (α := ℝ) N]
    have := (mul_le_mul_iff_left₀ (pow_pos hip k)).mp hu
    linarith [Nat.cast_nonneg (α := ℝ) N]

theorem powers_two_shift : Theta (fun n => (2:ℝ)^n) (fun n => (2:ℝ)^(n+1)) := by
  refine ⟨⟨1,one_pos,0,fun i _ => ?_⟩,2,by norm_num,0,fun i _ => ?_⟩
  · dsimp only; rw [pow_succ, one_mul]; linarith [show (0:ℝ) ≤ 2^i by positivity]
  · dsimp only; rw [pow_succ']

theorem factorial_shift : ¬Theta (fun n => (n.factorial:ℝ)) (fun n => ((n+1).factorial:ℝ)) := by
  rintro ⟨_,c,hc,N,hN⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (c+N)
  have hg : (N:ℝ) < i := by linarith
  have hu := hN i (Nat.cast_lt.mp hg).le
  dsimp only at hu; rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ] at hu
  have hp : (0:ℝ) < i.factorial := by exact_mod_cast Nat.factorial_pos i
  have := (mul_le_mul_iff_left₀ hp).mp hu
  linarith [Nat.cast_nonneg (α := ℝ) N]

-- Problem 3.6.
theorem O.pow (p : O f g) (hf : Nonneg f) (k : ℕ) :
    O (fun i => f i ^ k) (fun i => g i ^ k) := by
  obtain ⟨c,hc,N,hN⟩ := p
  refine ⟨c^k,pow_pos hc _,N,fun i hi => ?_⟩
  rw [← mul_pow]
  exact pow_le_pow_left₀ (hf i) (hN i hi) k

-- Problem 3.7. Doubling a linear exponent.
theorem exponential_counterexample :
    O (fun n => 2*(n:ℝ)) (fun n => (n:ℝ)) ∧
    ¬O (fun n => (2:ℝ)^(2*n)) (fun n => (2:ℝ)^n) := by
  refine ⟨⟨2,by norm_num,0,fun _ _ => le_rfl⟩,?_⟩
  rintro ⟨c,hc,N,hN⟩
  obtain ⟨i,hi⟩ := exists_nat_gt (c+N)
  have hg : (N:ℝ) < i := by linarith
  have hu := hN i (Nat.cast_lt.mp hg).le
  dsimp only at hu; rw [two_mul,pow_add] at hu
  have := (mul_le_mul_iff_left₀ (show 0 < (2:ℝ)^i by positivity)).mp hu
  have ht : (i:ℝ) < 2^i := by exact_mod_cast Nat.lt_two_pow_self (n := i)
  linarith [Nat.cast_nonneg (α := ℝ) N]

-- Problem 3.11.
def evenCost (n : ℕ) : ℝ := if n%2 = 0 then 1 else 0
def oddCost (n : ℕ) : ℝ := if n%2 = 1 then 1 else 0

theorem incomparable : ¬O evenCost oddCost ∧ ¬O oddCost evenCost := by
  constructor
  · rintro ⟨c,_,N,hN⟩
    have := hN (2*N) (by omega)
    norm_num [evenCost,oddCost] at this
  · rintro ⟨c,_,N,hN⟩
    have := hN (2*N+1) (by omega)
    norm_num [evenCost,oddCost,show (2*N+1)%2 = 1 by omega] at this

-- Problem 3.13. An infinite subsequence in the definition breaks transitivity.
def Often (f g : Cost) := ∃ d : ℝ, 0 < d ∧ ∀ N, ∃ i ≥ N, d*g i ≤ f i

theorem often_not_transitive :
    Often (fun _ => 0) evenCost ∧ Often evenCost (fun _ => 1) ∧
    ¬Often (fun _ => 0) (fun _ => 1) := by
  refine ⟨⟨1,one_pos,fun N => ⟨2*N+1,by omega,?_⟩⟩,
    ⟨1,one_pos,fun N => ⟨2*N,by omega,?_⟩⟩,?_⟩
  · simp [evenCost,show (2*N+1)%2 = 1 by omega]
  · simp [evenCost]
  · rintro ⟨d,hd,h⟩
    obtain ⟨i,_,hi⟩ := h 0
    linarith

end Algorithmics.Growth
