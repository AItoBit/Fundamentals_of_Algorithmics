import Mathlib.Tactic

/-! # §6.5. Fractional knapsack
The amount taken is measured in units of mass. For a positive weight w
and value v, taking x units earns x·(v/w), i.e. the fraction x/w of v. -/
namespace Fundamentals.Fractional
noncomputable section

structure Item where
  mass : ℝ
  price : ℝ
  available : 0 ≤ mass
  profitable : 0 ≤ price

def fromValue {w v : ℝ} (hw : 0 < w) (hv : 0 ≤ v) : Item :=
  ⟨w, v / w, hw.le, div_nonneg hv hw.le⟩

theorem fraction {w v : ℝ} (hw : 0 < w) (hv : 0 ≤ v) (x : ℝ) :
    x * (fromValue hw hv).price = x / w * v := by
  simp [fromValue, div_eq_mul_inv, mul_comm, mul_left_comm]

/-- Every load, including the empty and non-saturating ones. -/
inductive Load : List Item → ℝ → ℝ → Prop where
  | nil : Load [] 0 0
  | take {i : Item} {l x m v} : 0 ≤ x → x ≤ i.mass → Load l m v →
      Load (i::l) (x+m) (x*i.price+v)

def fill : List Item → ℝ → ℝ × ℝ
  | [], _ => (0,0)
  | i::l, c =>
    let x := min c i.mass
    let tail := fill l (c-x)
    (x+tail.1, x*i.price+tail.2)

theorem feasible (l : List Item) {c : ℝ} (hc : 0 ≤ c) :
    Load l (fill l c).1 (fill l c).2 ∧ (fill l c).1 ≤ c := by
  induction l generalizing c with
  | nil => exact ⟨.nil, hc⟩
  | cons i l ih =>
    have h := ih (sub_nonneg.mpr (min_le_left c i.mass))
    refine ⟨.take (le_min hc i.available) (min_le_right _ _) h.1, ?_⟩
    simp only [fill]
    linarith [h.2]

/-- The extra profit of any overweight alternative is at most its
excess mass times an upper bound on all remaining unit prices. -/
theorem marginal {l : List Item} {m v : ℝ} (load : Load l m v)
    (sorted : l.Pairwise (fun i j => j.price ≤ i.price))
    {r : ℝ} (hr : 0 ≤ r) (cap : ∀ i ∈ l, i.price ≤ r)
    {c : ℝ} (hc : 0 ≤ c) :
    v ≤ (fill l c).2 + max 0 ((m-c)*r) := by
  induction load generalizing c r with
  | nil => exact le_add_of_nonneg_right (le_max_left _ _)
  | @take i l x m v hx hi prev ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    let z := min c i.mass
    have hz : z ≤ c := min_le_left _ _
    have hi' := cap i List.mem_cons_self
    have step := ih tail i.profitable head (sub_nonneg.mpr hz)
    change x * i.price + v ≤ z*i.price + (fill l (c-z)).2 + max 0 ((x+m-c)*r)
    have bound : (x+m-c)*i.price ≤ max 0 ((x+m-c)*r) := by
      rcases le_total (x+m-c) 0 with h|h
      · exact le_max_of_le_left (mul_nonpos_of_nonpos_of_nonneg h i.profitable)
      · exact le_max_of_le_right (mul_le_mul_of_nonneg_left hi' h)
    rcases le_total ((m-(c-z))*i.price) 0 with h|h
    · rw [max_eq_left h] at step
      have hm : 0 ≤ m := by
        have nonneg {s : List Item} {w p : ℝ} (hs : Load s w p) : 0 ≤ w := by
          induction hs with
          | nil => exact le_rfl
          | take ha _ _ hrec => exact add_nonneg ha hrec
        exact nonneg prev
      rcases le_total c i.mass with hc'|hc'
      · have : z = c := min_eq_left hc'
        nlinarith [mul_nonneg hm i.profitable]
      · have : x ≤ z := le_min (hi.trans hc') hi
        linarith [mul_le_mul_of_nonneg_right this i.profitable,
          le_max_left (0:ℝ) ((x+m-c)*r)]
    · rw [max_eq_right h] at step
      linarith

/-- Theorem 6.5.1. Ties in value per unit mass may be broken arbitrarily. -/
theorem optimal {l : List Item} (sorted : l.Pairwise (fun i j => j.price ≤ i.price))
    {c : ℝ} (hc : 0 ≤ c) {m v : ℝ} (load : Load l m v) (hm : m ≤ c) :
    v ≤ (fill l c).2 := by
  cases l with
  | nil => cases load; exact le_rfl
  | cons i l =>
    have top : ∀ j ∈ i::l, j.price ≤ i.price := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact le_rfl
      · exact (List.pairwise_cons.mp sorted).1 _ h
    have h := marginal load sorted i.profitable top hc
    rwa [max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hm) i.profitable),
      add_zero] at h

/-- Problem 6.18. With unlimited supply, one maximal-density item suffices. -/
theorem unlimited (p x : ℕ → ℝ) (n : ℕ) {r c : ℝ} (hr : 0 ≤ r)
    (mass : ∑ i ∈ Finset.range n, x i ≤ c)
    (hx : ∀ i, 0 ≤ x i) (hp : ∀ i, p i ≤ r) :
    ∑ i ∈ Finset.range n, x i * p i ≤ c * r := by
  apply le_trans _ (mul_le_mul_of_nonneg_right mass hr)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hp i) (hx i)

end
end Fundamentals.Fractional
