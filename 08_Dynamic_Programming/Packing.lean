import Std

/-! Chapter 8. The principle of optimality for making change and 0/1
knapsack. Rows are indexed by suffixes, so the first input item is the
last row processed. -/
namespace Algorithmics.Dynamic

/-! §§8.2–8.3. None denotes an unreachable amount. The flag distinguishes
an unlimited supply of each denomination from a list of individual coins. -/

def cheaper : Option Nat → Option Nat → Option Nat
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def coins (reuse : Bool) : List Nat → Nat → Option Nat
  | [], t => if t = 0 then some 0 else none
  | d :: ds, t =>
    if _h : 0 < d ∧ d ≤ t then
      cheaper (coins reuse ds t)
        ((coins reuse (if reuse then d :: ds else ds) (t-d)).map Nat.succ)
    else coins reuse ds t
termination_by ds t => (t, ds.length)
decreasing_by all_goals simp_wf; first | omega | exact Or.inl (by omega)

/-- A legal payment, with the denominations used in list order.
Zero-value pieces are ignored. -/
inductive Payment (reuse : Bool) : List Nat → Nat → Nat → Prop
  | empty : Payment reuse [] 0 0
  | skip {ds t k} (d : Nat) : Payment reuse ds t k → Payment reuse (d::ds) t k
  | spend {ds d t k} (hd : 0 < d) :
      Payment reuse (if reuse then d::ds else ds) t k → Payment reuse (d::ds) (t+d) (k+1)

def Minimum (P : Nat → Prop) : Option Nat → Prop
  | none => ∀ k, ¬ P k
  | some n => P n ∧ ∀ k, P k → n ≤ k

theorem cheaper_min {P Q : Nat → Prop} {a b : Option Nat}
    (ha : Minimum P a) (hb : Minimum Q b) :
    Minimum (fun k => P k ∨ Q k) (cheaper a b) := by
  cases a <;> cases b <;> simp only [Minimum, cheaper] at *
  · exact fun k => fun h => h.elim (ha k) (hb k)
  · exact ⟨.inr hb.1, fun k h => h.elim (fun h => False.elim (ha k h)) (hb.2 k)⟩
  · exact ⟨.inl ha.1, fun k h => h.elim (ha.2 k) (fun h => False.elim (hb k h))⟩
  · rename_i x y
    constructor
    · by_cases h : x ≤ y
      · rw [Nat.min_eq_left h]; exact .inl ha.1
      · rw [Nat.min_eq_right (by omega)]; exact .inr hb.1
    · intro k h
      rcases h with h | h
      · exact Nat.le_trans (Nat.min_le_left _ _) (ha.2 _ h)
      · exact Nat.le_trans (Nat.min_le_right _ _) (hb.2 _ h)

theorem one_more {P : Nat → Prop} {a : Option Nat} (ha : Minimum P a) :
    Minimum (fun k => ∃ j, k = j+1 ∧ P j) (a.map Nat.succ) := by
  cases a with
  | none => exact fun _ ⟨j,_,hj⟩ => ha j hj
  | some a => exact ⟨⟨a,rfl,ha.1⟩, fun _ ⟨j,h,hj⟩ => h.symm ▸ Nat.succ_le_succ (ha.2 j hj)⟩

theorem coins_correct (r : Bool) (ds : List Nat) (t : Nat) :
    Minimum (Payment r ds t) (coins r ds t) := by
  induction ds, t using coins.induct r with
  | case1 =>
    rw [coins, if_pos rfl]
    exact ⟨.empty, fun _ _ => Nat.zero_le _⟩
  | case2 t h =>
    rw [coins, if_neg h]
    intro k hp
    cases hp
    contradiction
  | case3 d ds t hd ih₁ ih₂ =>
    rw [coins, dif_pos hd]
    have he : Payment r (d::ds) t = (fun k => Payment r ds t k ∨
        ∃ j, k = j+1 ∧ Payment r (if r then d::ds else ds) (t-d) j) := by
      funext k
      apply propext
      constructor
      · intro hp
        cases hp with
        | skip _ h => exact .inl h
        | spend _ h => exact .inr ⟨_,rfl,by simpa using h⟩
      · rintro (h | ⟨j,rfl,h⟩)
        · exact .skip d h
        · simpa [Nat.sub_add_cancel hd.2] using Payment.spend (reuse := r) (ds := ds) hd.1 h
    rw [he]
    exact cheaper_min ih₁ (one_more ih₂)
  | case4 d ds t hd ih =>
    rw [coins, dif_neg hd]
    have he : Payment r (d::ds) t = Payment r ds t := by
      funext k
      apply propext
      refine ⟨?_, .skip d⟩
      intro hp
      cases hp with
      | skip _ h => exact h
      | spend _ _ => omega
    rw [he]
    exact ih

/-- §8.2 and Problem 8.9. Bounded stocks are represented by repeated pieces. -/
theorem change_examples :
    coins true [6,4,1] 8 = some 2 ∧ coins true [6,4] 7 = none ∧
    coins false [6,4,1,1] 8 = some 3 ∧ coins false [6,4,4,1,1] 8 = some 2 := by
  simp [coins, cheaper]

/-! §8.4. Knapsack with pairs (weight,value). A feasible choice is any
sublist fitting in the capacity, including the empty sublist. -/
abbrev Item := Nat × Nat

def weight (xs : List Item) := (xs.map Prod.fst).sum
def value (xs : List Item) := (xs.map Prod.snd).sum

def opt : List Item → Nat → Nat
  | [], _ => 0
  | (w,v) :: xs, c =>
    if w ≤ c then max (opt xs c) (v + opt xs (c-w)) else opt xs c

/-- Attainment of the computed optimum. -/
theorem opt_attained (xs : List Item) (c : Nat) :
    ∃ ys, ys.Sublist xs ∧ weight ys ≤ c ∧ value ys = opt xs c := by
  induction xs generalizing c with
  | nil => exact ⟨[], .slnil, Nat.zero_le _, rfl⟩
  | cons x xs ih =>
    obtain ⟨w,v⟩ := x
    obtain ⟨ys,hy,hw,hv⟩ := ih c
    rw [opt]
    split
    · rename_i h
      by_cases he : v + opt xs (c-w) ≤ opt xs c
      · exact ⟨ys, .cons _ hy, hw, by rw [Nat.max_eq_left he, hv]⟩
      · obtain ⟨zs,hz,hzw,hzv⟩ := ih (c-w)
        refine ⟨(w,v)::zs, .cons₂ _ hz, ?_, ?_⟩
        · change w + weight zs ≤ c
          omega
        · change v + value zs = _
          rw [hzv, Nat.max_eq_right (by omega)]
    · exact ⟨ys, .cons _ hy, hw, hv⟩

theorem opt_upper {xs ys : List Item} {c : Nat} (hs : ys.Sublist xs) (hw : weight ys ≤ c) :
    value ys ≤ opt xs c := by
  induction xs generalizing ys c with
  | nil =>
    cases hs
    exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨w,v⟩ := x
    rw [opt]
    rcases List.sublist_cons_iff.mp hs with h | ⟨zs,rfl,h⟩
    · have h' := ih h hw
      split <;> omega
    · change w + weight zs ≤ c at hw
      change v + value zs ≤ _
      have h' := ih h (show weight zs ≤ c-w by omega)
      rw [if_pos (show w ≤ c by omega)]
      omega

/-- Problems 8.11–8.12. Rolling array with all capacities up to W.
No negative infinity is necessary, since skipping an item is always feasible. -/
def row (W : Nat) : List Item → Array Nat
  | [] => Array.ofFn fun _ : Fin (W+1) => 0
  | (w,v) :: xs =>
    let prev := row W xs
    Array.ofFn fun i : Fin (W+1) =>
      let skip := prev[i.val]?.getD 0
      if w ≤ i.val then max skip (v+(prev[i.val-w]?.getD 0)) else skip

theorem row_correct {c W : Nat} (h : c ≤ W) (xs : List Item) :
    (row W xs)[c]? = some (opt xs c) := by
  induction xs generalizing c with
  | nil => simp [row, opt, Nat.lt_succ_of_le h]
  | cons x xs ih =>
    obtain ⟨w,v⟩ := x
    have hc := ih h
    have hd := ih (show c-w ≤ W by omega)
    simp [row, opt, Nat.lt_succ_of_le h, hc, hd]

/-- §8.4 and Figure 8.4. Value density fails for indivisible items. -/
theorem knapsack_examples :
    opt [(6,8),(5,5),(5,5)] 10 = 10 ∧
    opt [(7,28),(6,22),(5,18),(2,6),(1,1)] 11 = 40 ∧
    opt [(1,1),(2,6),(5,18),(6,22),(7,28)] 11 = 40 := by decide

end Algorithmics.Dynamic
