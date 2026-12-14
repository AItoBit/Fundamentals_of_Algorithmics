import Asymptotic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp

/-! # §§4.7.5–4.7.6. Range transformations and asymptotic recurrences

The comparison argument works with an arbitrary finite initial segment and needs
no monotonicity of the measured cost. Integer division rounds down. -/
namespace Algorithmics.Growth

-- Example 4.7.15. Rescale before squaring to avoid logarithms of intermediate values.
theorem range_transform (t : Cost) (base : t 1 = 1/3)
    (step : ∀ i : ℕ, t (2^(i+1)) = (2:ℝ)^(i+1) * (t (2^i))^2) (k : ℕ) :
    t (2^k) = ((4:ℝ)/3)^(2^k:ℕ) / (4*2^k) := by
  induction k with
  | zero => norm_num [base]
  | succ k ih =>
    rw [step,ih,pow_succ (2:ℕ),pow_mul,pow_succ (2:ℝ)]
    field_simp
    ring

def Divide (b : ℕ) (a : ℝ) (t f : Cost) :=
  ∃ N, ∀ n ≥ N, t n = a*t (n/b) + f n

variable {b : ℕ} {a : ℝ} {t u f g : Cost}

-- (4.35)–(4.37). One side of the sandwich. The threshold lemma absorbs
-- all exceptional base cases into the same multiplicative constant.
theorem divide_compare (hb : 1 < b) (ha : 0 ≤ a)
    (pt : Divide b a t f) (pu : Divide b a u g)
    (hu : ∀ n ≥ 1, 0 < u n) (hg : ∃ J, ∀ n ≥ J, 0 ≤ g n) (p : O f g) : O t u := by
  obtain ⟨J,hJ⟩ := hg
  obtain ⟨M,hm⟩ := pt
  obtain ⟨N,hn⟩ := pu
  obtain ⟨c,hc,K,hk⟩ := p
  let L := M+N+K+b+J
  let headCost : Cost := fun i => if i < L then t i else 0
  have hh : O headCost u := by
    refine ⟨1,one_pos,L,fun i hi => ?_⟩
    have := hu i (by unfold L at hi; omega)
    simp [headCost,not_lt.mpr hi,this.le]
  obtain ⟨d,hd,h₀⟩ := threshold hh hu
  refine ⟨c+d,by positivity,1,fun i hi => ?_⟩
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases small : i < L
    · have h := h₀ i hi
      simp only [headCost,if_pos small] at h
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (hu i hi).le)
    unfold L at small
    have j := ih (i/b) (Nat.div_lt_self hi hb) (Nat.div_pos (by omega) (by omega))
    rw [hm i (by omega),hn i (by omega)]
    linarith [mul_le_mul_of_nonneg_left j ha,hk i (by omega),mul_nonneg hd.le (hJ i (by omega))]

-- Example 4.7.16. Reference work at level i is B^i where B = b^k.
def levelCost (a B : ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => a * levelCost a B i + B^(i+1)

theorem level_formula (a B : ℝ) (i : ℕ) :
    (a-B)*levelCost a B i = a^(i+1)-B^(i+1) := by
  induction i with
  | zero => simp [levelCost]
  | succ i ih =>
    rw [levelCost,pow_succ a (i+1),pow_succ B (i+1)]
    linarith [congrArg (fun x => a*x) ih]

theorem critical_formula (B : ℝ) (i : ℕ) : levelCost B B i = (i+1:ℝ)*B^i := by
  induction i with
  | zero => simp [levelCost]
  | succ i ih => rw [levelCost,ih,pow_succ]; push_cast; ring

theorem level_lower {B : ℝ} (ha : 0 < a) (hB : 0 < B) (i : ℕ) :
    a^i ≤ levelCost a B i ∧ B^i ≤ levelCost a B i := by
  induction i with
  | zero => simp [levelCost]
  | succ i ih =>
    rw [levelCost,pow_succ' a]
    have h := mul_le_mul_of_nonneg_left ih.1 ha.le
    have h' := (pow_pos ha i).le.trans ih.1
    exact ⟨h.trans (le_add_of_nonneg_right (by positivity)),
      le_add_of_nonneg_left (mul_nonneg ha.le h')⟩

def levels (b : ℕ) (a B : ℝ) : Cost := fun n => levelCost a B (Nat.log b n)
def geometric (b : ℕ) (B : ℝ) : Cost := fun n => B^(Nat.log b n)

theorem levels_recur (hb : 1 < b) (a B : ℝ) :
    Divide b a (levels b a B) (geometric b B) := by
  refine ⟨b,fun n hn => ?_⟩
  simp only [levels,geometric,Nat.log_of_one_lt_of_le hb hn,levelCost]

theorem geometric_polynomial (hb : 1 < b) (k : ℕ) :
    Theta (geometric b ((b:ℝ)^k)) (fun n => (n:ℝ)^k) := by
  have hb' : (0:ℝ) < b := by positivity
  have bounds (n : ℕ) (hn : 1 ≤ n) :
      geometric b ((b:ℝ)^k) n ≤ (n:ℝ)^k ∧
      (n:ℝ)^k ≤ (b:ℝ)^k * geometric b ((b:ℝ)^k) n := by
    unfold geometric
    rw [← pow_mul, Nat.mul_comm k, pow_mul, ← mul_pow]
    constructor
    · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.pow_log_le_self b (show n ≠ 0 by omega)) _
    · have h := (Nat.lt_pow_succ_log_self hb n).le
      rw [pow_succ'] at h
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) _
  exact ⟨⟨1,one_pos,1,fun n hn => by simpa using (bounds n hn).1⟩,
    (b:ℝ)^k,by positivity,1,fun n hn => (bounds n hn).2⟩

theorem geometric_real (hb : 1 < b) (ha : 1 ≤ a) :
    Theta (geometric b a) (fun n => (n:ℝ) ^ Real.logb b a) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  have hb₀ : (0:ℝ) < b := by linarith
  have ha₀ : (0:ℝ) < a := by linarith
  let p := Real.logb b a
  have hp := Real.logb_nonneg hb' ha
  have map (i : ℕ) : ((b:ℝ)^i)^p = a^i := by
    rw [← Real.rpow_natCast_mul hb₀.le,mul_comm, Real.rpow_mul hb₀.le,
      Real.rpow_natCast, Real.rpow_logb hb₀ hb'.ne' ha₀]
  refine ⟨⟨1,one_pos,1,fun n hn => ?_⟩,a,ha₀,1,fun n hn => ?_⟩
  · dsimp [geometric]
    rw [one_mul,← map (Nat.log b n)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast Nat.pow_log_le_self b (show n ≠ 0 by omega)) hp
  · dsimp [geometric]
    rw [← pow_succ',← map (Nat.log b n + 1)]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Nat.lt_pow_succ_log_self hb n).le) hp

theorem divide_levels_O (hb : 1 < b) (ha : 0 < a) (k : ℕ)
    (ht : Divide b a t f) (hf : O f (fun n => (n:ℝ)^k)) :
    O t (levels b a ((b:ℝ)^k)) := by
  have hp : (0:ℝ) < (b:ℝ)^k := by positivity
  exact divide_compare hb ha.le ht (levels_recur hb _ _)
    (fun n _ => lt_of_lt_of_le (pow_pos ha _) (level_lower ha hp (Nat.log b n)).1)
    ⟨1,fun _ _ => (pow_pos hp _).le⟩ (hf.trans (geometric_polynomial hb k).2)

theorem divide_levels (hb : 1 < b) (ha : 0 < a) (k : ℕ)
    (ht : Divide b a t f) (tp : ∀ n ≥ 1, 0 < t n)
    (hf : Theta f (fun n => (n:ℝ)^k)) :
    Theta t (levels b a ((b:ℝ)^k)) :=
  by
  obtain ⟨d,hd,N,hN⟩ := duality.mpr hf.2
  have fp : ∃ J, ∀ n ≥ J, 0 ≤ f n := ⟨N,fun n hn => le_trans (by positivity) (hN n hn)⟩
  exact ⟨divide_levels_O hb ha k ht hf.1,divide_compare hb ha.le (levels_recur hb _ _)
    ht tp fp ((geometric_polynomial hb k).1.trans hf.2)⟩

theorem levels_subcritical (hb : 1 < b) (ha : 0 < a) (k : ℕ) (h : a < (b:ℝ)^k) :
    Theta (levels b a ((b:ℝ)^k)) (fun n => (n:ℝ)^k) := by
  let B := (b:ℝ)^k
  have hB : 0 < B := ha.trans h
  have hgap : 0 < B-a := sub_pos.mpr h
  apply Theta.trans _ (geometric_polynomial hb k)
  refine ⟨⟨(B-a)⁻¹*B,by positivity,0,fun n _ => ?_⟩,
    1,one_pos,0,fun n _ => ?_⟩
  · rw [mul_assoc,le_inv_mul_iff₀ hgap]
    change (B-a)*levelCost a B (Nat.log b n) ≤ B*B^(Nat.log b n)
    have hh := level_formula a B (Nat.log b n)
    rw [pow_succ' B] at hh
    linarith [pow_pos ha (Nat.log b n+1)]
  · rw [one_mul]; exact (level_lower ha hB _).2

theorem levels_supercritical (hb : 1 < b) (ha : 1 ≤ a) (k : ℕ) (h : (b:ℝ)^k < a) :
    Theta (levels b a ((b:ℝ)^k)) (fun n => (n:ℝ)^Real.logb b a) := by
  let B := (b:ℝ)^k
  have hB : 0 < B := by unfold B; positivity
  have ha' : 0 < a := by linarith
  have hgap : 0 < a-B := sub_pos.mpr h
  apply Theta.trans _ (geometric_real hb ha)
  refine ⟨⟨(a-B)⁻¹*a,by positivity,0,fun n _ => ?_⟩,
    1,one_pos,0,fun n _ => ?_⟩
  · rw [mul_assoc,le_inv_mul_iff₀ hgap]
    change (a-B)*levelCost a B (Nat.log b n) ≤ a*a^(Nat.log b n)
    rw [level_formula,pow_succ' a]
    exact sub_le_self _ (pow_pos hB _).le
  · rw [one_mul]; exact (level_lower ha' hB _).1

theorem levels_critical (hb : 1 < b) (k : ℕ) :
    Theta (levels b ((b:ℝ)^k) ((b:ℝ)^k)) (fun n => (n:ℝ)^k * Nat.log b n) := by
  have hp : (0:ℝ) < (b:ℝ)^k := by positivity
  obtain ⟨⟨c,hc,M,hm⟩,d,hd,N,hn⟩ := geometric_polynomial hb k
  refine ⟨⟨2*c,by positivity,M+b,fun n hi => ?_⟩,d,hd,N,fun n hi => ?_⟩
  · have hl : (1:ℝ) ≤ Nat.log b n := by exact_mod_cast Nat.log_pos hb (by omega : b ≤ n)
    dsimp [levels]
    rw [critical_formula]
    have h := mul_le_mul (show (Nat.log b n:ℝ)+1 ≤ 2*Nat.log b n by linarith)
      (hm n (by omega)) (pow_pos hp _).le (by positivity)
    dsimp [geometric] at h
    linarith
  · dsimp [levels]
    rw [critical_formula]
    have h := mul_le_mul_of_nonneg_right (hn n hi) (Nat.cast_nonneg (α := ℝ) (Nat.log b n))
    dsimp [geometric] at h
    linarith [mul_pos hd (pow_pos hp (Nat.log b n))]

-- The three alternatives of Example 4.7.16. Nat.log b is the floor logarithm.
theorem master (hb : 1 < b) (ha : 1 ≤ a) (k : ℕ)
    (ht : Divide b a t f) (tp : ∀ n ≥ 1, 0 < t n)
    (hf : Theta f (fun n => (n:ℝ)^k)) :
    (a < (b:ℝ)^k → Theta t (fun n => (n:ℝ)^k)) ∧
    (a = (b:ℝ)^k → Theta t (fun n => (n:ℝ)^k * Nat.log b n)) ∧
    ((b:ℝ)^k < a → Theta t (fun n => (n:ℝ)^Real.logb b a)) := by
  have hp := divide_levels hb (by linarith : 0 < a) k ht tp hf
  refine ⟨fun h => hp.trans (levels_subcritical hb (by linarith) k h),?_,
    fun h => hp.trans (levels_supercritical hb ha k h)⟩
  intro h; rw [h] at hp
  exact hp.trans (levels_critical hb k)

-- (4.36) for arbitrary eventual linear overhead.
theorem four_halves (ht : Divide 2 4 t f) (tp : ∀ n ≥ 1, 0 < t n)
    (hf : Theta f (fun n => (n:ℝ))) : Theta t (fun n => (n:ℝ)^2) := by
  have h := (master (by decide) (by norm_num) 1 ht tp (by simpa using hf)).2.2 (by norm_num)
  have he : Real.logb 2 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.logb_pow,Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    norm_num
  simpa [he] using h

-- Problems 4.6–4.8. The only parameter changed is the number of recursive calls.
theorem eight_calls (ht : Divide 2 8 t f) (tp : ∀ n ≥ 1, 0 < t n)
    (hf : Theta f (fun n => (n:ℝ)^3)) :
    Theta t (fun n => (n:ℝ)^3 * Nat.log 2 n) :=
  (master (by decide) (by norm_num) 3 ht tp hf).2.1 (by norm_num)

theorem nine_calls (ht : Divide 2 9 t f) (tp : ∀ n ≥ 1, 0 < t n)
    (hf : Theta f (fun n => (n:ℝ)^3)) :
    Theta t (fun n => (n:ℝ)^Real.logb 2 9) :=
  (master (by decide) (by norm_num) 3 ht tp hf).2.2 (by norm_num)

theorem seven_calls (ht : Divide 2 7 t f) (tp : ∀ n ≥ 1, 0 < t n)
    (hf : Theta f (fun n => (n:ℝ)^3)) :
    Theta t (fun n => (n:ℝ)^3) :=
  (master (by decide) (by norm_num) 3 ht tp hf).1 (by norm_num)

-- Problem 4.9. The nested loops produce n(n+1)/2 lines per invocation.
theorem waste (ht : Divide 2 4 t (fun n => (n:ℝ)*(n+1)/2)) (tp : ∀ n ≥ 1, 0 < t n) :
    Theta t (fun n => (n:ℝ)^2 * Nat.log 2 n) := by
  refine (master (by decide) (by norm_num) 2 ht tp ?_).2.1 (by norm_num)
  refine ⟨⟨1,one_pos,1,fun n hn => ?_⟩,2,by norm_num,0,fun n _ => ?_⟩
  · have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  · nlinarith [Nat.cast_nonneg (α := ℝ) n]

end Algorithmics.Growth
