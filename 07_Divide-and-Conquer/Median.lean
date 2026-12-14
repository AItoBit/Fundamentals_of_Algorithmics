import Std

/-! # §7.5 • Selection by median of medians (Theorem 7.5.1)

Indices are zero-based. A rank is specified by two counts, so tied keys are
handled without assuming distinctness. The measured work is the sum of input
lengths at *all* calls, including the recursive calls to choose pivots.
-/

namespace Algorithmics.DivideConquer.Selection

def below (p : Nat) (xs : List Nat) := xs.filter (· < p)
def upto (p : Nat) (xs : List Nat) := xs.filter (· ≤ p)
def above (p : Nat) (xs : List Nat) := xs.filter (fun x => !(x ≤ p))

def Rank (xs : List Nat) (i p : Nat) :=
  (below p xs).length ≤ i ∧ i < (upto p xs).length

theorem Rank.mem {xs : List Nat} {i p : Nat} (h : Rank xs i p) : p ∈ xs := by
  apply Classical.byContradiction
  intro absent
  have eq : below p xs = upto p xs := by
    apply List.filter_congr
    intro x hx
    have ne : x ≠ p := fun e => absent (e ▸ hx)
    simp; omega
  unfold Rank at h
  rw [eq] at h
  omega

private theorem partition (xs : List Nat) (p : Nat) :
    (upto p xs ++ above p xs).Perm xs := List.filter_append_perm (· ≤ p) xs

private theorem partition_size (xs : List Nat) (p : Nat) :
    (upto p xs).length + (above p xs).length = xs.length := by
  simpa only [List.length_append] using (partition xs p).length_eq

private theorem low_lift (xs : List Nat) (p i q : Nat)
    (h : Rank (below p xs) i q) : Rank xs i q := by
  have lt : q < p := of_decide_eq_true (List.mem_filter.mp h.mem).2
  have a : below q (below p xs) = below q xs := by
    unfold below; rw [List.filter_filter]
    apply List.filter_congr; intro x _; simp; omega
  have b : upto q (below p xs) = upto q xs := by
    unfold upto below; rw [List.filter_filter]
    apply List.filter_congr; intro x _; simp; omega
  simpa only [Rank,a,b] using h

private theorem high_lift (xs : List Nat) (p i q : Nat) (hi : (upto p xs).length ≤ i)
    (h : Rank (above p xs) (i-(upto p xs).length) q) : Rank xs i q := by
  have gt := (List.mem_filter.mp h.mem).2
  simp at gt
  have a : below q (upto p xs) = upto p xs := by
    apply List.filter_eq_self.mpr
    intro x hx
    have := (List.mem_filter.mp hx).2
    simp at this ⊢; omega
  have b : upto q (upto p xs) = upto p xs := by
    apply List.filter_eq_self.mpr
    intro x hx
    have := (List.mem_filter.mp hx).2
    simp at this ⊢; omega
  have l := ((partition xs p).filter (fun x => decide (x < q))).length_eq
  have r := ((partition xs p).filter (fun x => decide (x ≤ q))).length_eq
  rw [List.filter_append,List.length_append] at l r
  change (below q (upto p xs)).length + (below q (above p xs)).length = (below q xs).length at l
  change (upto q (upto p xs)).length + (upto q (above p xs)).length = (upto q xs).length at r
  rw [a] at l
  rw [b] at r
  unfold Rank at h ⊢
  omega

/-- Only used on groups of at most five. -/
def tiny (xs : List Nat) (i : Nat) :=
  ((xs.mergeSort (fun a b => decide (a ≤ b)))[i]?).getD 0

private theorem rank_sorted (ys : List Nat) (i : Nat) (hi : i < ys.length)
    (sorted : ys.Pairwise (· ≤ ·)) : Rank ys i ys[i] := by
  have mono : ∀ j k (hj : j < ys.length) (hk : k < ys.length), j ≤ k → ys[j] ≤ ys[k] := by
    intro j k hj hk h
    by_cases e : j = k
    · subst k; exact Nat.le_refl _
    exact List.pairwise_iff_getElem.mp sorted j k hj hk (by omega)
  constructor
  · have eq : below ys[i] (ys.drop i) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_drop]
      exact fun h => Nat.not_lt_of_ge (mono i (i+j) hi (by simp at hj; omega) (by omega))
        (of_decide_eq_true h)
    have h := List.length_filter_le (fun x => decide (x < ys[i])) (ys.take i)
    have e : below ys[i] ys = below ys[i] (ys.take i) ++ below ys[i] (ys.drop i) := by
      unfold below; rw [← List.filter_append,List.take_append_drop]
    rw [e,eq,List.append_nil]
    rw [List.length_take] at h
    exact Nat.le_trans h (Nat.min_le_left _ _)
  · have eq : upto ys[i] (ys.take (i+1)) = ys.take (i+1) := by
      apply List.filter_eq_self.mpr
      intro x hx
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
      rw [List.getElem_take]
      simp only [List.length_take] at hj
      exact decide_eq_true (mono j i (by omega) hi (by omega))
    have e : upto ys[i] ys = upto ys[i] (ys.take (i+1)) ++ upto ys[i] (ys.drop (i+1)) := by
      unfold upto; rw [← List.filter_append,List.take_append_drop]
    rw [e,eq,List.length_append,List.length_take]
    omega

theorem tiny_rank (xs : List Nat) (i : Nat) (hi : i < xs.length) : Rank xs i (tiny xs i) := by
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  have perm : ys.Perm xs := List.mergeSort_perm _ _
  have bound : i < ys.length := by rw [perm.length_eq]; exact hi
  have sorted : ys.Pairwise (· ≤ ·) := by
    have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) xs
    simpa [ys] using h
  have eq : tiny xs i = ys[i] := by
    change ys[i]?.getD 0 = _
    rw [List.getElem?_eq_getElem bound]; rfl
  rw [eq]
  have h := rank_sorted ys i bound sorted
  unfold Rank below upto at h ⊢
  rw [(perm.filter _).length_eq, (perm.filter _).length_eq] at h
  exact h

/-- One median per complete disjoint block of five. -/
def groupMedians : List Nat → List Nat
  | a::b::c::d::e::xs => tiny [a,b,c,d,e] 2 :: groupMedians xs
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => []

theorem group_count (xs : List Nat) : (groupMedians xs).length = xs.length / 5 := by
  induction xs using groupMedians.induct <;> simp [groupMedians, *] <;> omega

private theorem monotone_counts (xs : List Nat) (p q : Nat) (h : p ≤ q) :
    (below p xs).length ≤ (below q xs).length ∧ (upto p xs).length ≤ (upto q xs).length := by
  induction xs with
  | nil => simp [below,upto]
  | cons x xs ih =>
    simp only [below,upto,List.filter_cons] at *
    constructor <;> split <;> split <;> simp only [List.length_cons,decide_eq_true_eq] at * <;> omega

private theorem block_bounds (g : List Nat) (h : g.length = 5) (m p : Nat) (rank : Rank g 2 m) :
    (below p g).length + 3 ≤ 5 + 3*(if m < p then 1 else 0) ∧
    3*(if m ≤ p then 1 else 0) ≤ (upto p g).length := by
  unfold Rank at rank
  constructor
  · split
    · have b : (below p g).length ≤ g.length := List.length_filter_le _ _
      omega
    · have := (monotone_counts g p m (by omega)).1
      omega
  · split
    · have := (monotone_counts g m p (by omega)).2
      omega
    · omega

/-- Figure 7.6. A median on the appropriate side of p certifies three
elements on that side in its own block. The remainder is unrestricted. -/
theorem group_bounds (xs : List Nat) (p : Nat) :
    (below p xs).length + 3*(groupMedians xs).length ≤
      xs.length + 3*(below p (groupMedians xs)).length ∧
    3*(upto p (groupMedians xs)).length ≤ (upto p xs).length := by
  induction xs using groupMedians.induct with
  | case1 a b c d e xs ih =>
    let g := [a,b,c,d,e]
    let m := tiny g 2
    have hg : g.length = 5 := rfl
    have block := block_bounds g hg m p (tiny_rank g 2 (by omega))
    have step : groupMedians (g++xs) = m :: groupMedians xs := rfl
    change (below p (g++xs)).length + 3*(groupMedians (g++xs)).length ≤
        (g++xs).length + 3*(below p (groupMedians (g++xs))).length ∧
      3*(upto p (groupMedians (g++xs))).length ≤ (upto p (g++xs)).length
    simp only [step,below,upto,List.filter_append,List.length_append,List.length_cons,
      List.filter_cons,decide_eq_true_eq] at *
    by_cases h : m < p <;> by_cases h' : m ≤ p <;>
      simp only [h,h',if_true,if_false,List.length_cons] at block ⊢ <;> omega
  | _ =>
    rw [groupMedians]
    simp only [below,upto,List.filter_nil,List.length_nil,Nat.mul_zero,Nat.add_zero]
    constructor
    · first | exact List.length_filter_le _ _ | omega
    · omega

/-- The pivot bounds are phrased for strict subproblems and so include ties. -/
theorem pivot_bounds (xs : List Nat) (p : Nat)
    (rank : Rank (groupMedians xs) (((groupMedians xs).length-1)/2) p) :
    2*(below p xs).length + 3*(xs.length/5) ≤ 2*xs.length ∧
    2*(above p xs).length + 3*(xs.length/5) ≤ 2*xs.length := by
  have g := group_bounds xs p
  have count := group_count xs
  have size := partition_size xs p
  unfold Rank at rank
  omega

/-- The arithmetic step behind (7.6)–(7.8). Retaining the exact number
of full blocks permits the constant 20 even at the small threshold n=5. -/
private theorem budget (n m : Nat) (hn : 5 ≤ n) (hm : 2*m + 3*(n/5) ≤ 2*n) :
    m < n ∧ n + 20*(n/5) + 20*m ≤ 20*n := by
  omega

/-- Select the i-th item, counting one unit per item processed at a node.
Fuel is a structural bound on depth; the initial list length suffices. -/
def run : Nat → List Nat → Nat → Nat × Nat
  | 0, _, _ => (0,0)
  | fuel+1, xs, i =>
    if xs.length < 5 then (tiny xs i, xs.length)
    else
      let g := groupMedians xs
      let pivot := run fuel g ((g.length-1)/2)
      let p := pivot.1
      let base := xs.length + pivot.2
      if i < (below p xs).length then
        let r := run fuel (below p xs) i
        (r.1,base+r.2)
      else if i < (upto p xs).length then (p,base)
      else
        let r := run fuel (above p xs) (i-(upto p xs).length)
        (r.1,base+r.2)

private theorem run_correct (fuel : Nat) (xs : List Nat) (i : Nat)
    (depth : xs.length ≤ fuel) (valid : i < xs.length) :
    Rank xs i (run fuel xs i).1 ∧ xs.length ≤ (run fuel xs i).2 ∧
      (run fuel xs i).2 ≤ 20*xs.length := by
  induction fuel generalizing xs i with
  | zero => omega
  | succ k ih =>
    rw [run]
    split
    · exact ⟨tiny_rank xs i valid, Nat.le_refl _, by dsimp; omega⟩
    rename_i large
    let g := groupMedians xs
    let j := (g.length-1)/2
    let p := (run k g j).1
    have size : g.length = xs.length/5 := group_count xs
    obtain ⟨rank,_,cost⟩ := ih g j (by omega) (by unfold j; omega)
    have sides := pivot_bounds xs p rank
    have low := budget _ _ (by omega : 5 ≤ xs.length) sides.1
    have high := budget _ _ (by omega : 5 ≤ xs.length) sides.2
    dsimp only
    split
    · rename_i h
      obtain ⟨r,_,c⟩ := ih (below p xs) i (by omega) h
      refine ⟨low_lift xs p i _ r,?_,?_⟩ <;> dsimp [p,j,g] at * <;> omega
    · rename_i left
      split
      · rename_i right
        exact ⟨⟨Nat.le_of_not_gt left,right⟩,by dsimp [p,j,g] at *; omega,by dsimp [p,j,g] at *; omega⟩
      · rename_i right
        have h : (upto p xs).length ≤ i := Nat.le_of_not_gt right
        have sz := partition_size xs p
        obtain ⟨r,_,c⟩ := ih (above p xs) (i-(upto p xs).length) (by omega) (by omega)
        refine ⟨high_lift xs p i _ h r,?_,?_⟩ <;> dsimp [p,j,g] at * <;> omega

def select (xs : List Nat) (i : Nat) := run xs.length xs i

/-- Theorem 7.5.1. Selection with the recursive pseudomedian has the
specified order statistic and linear total scanned volume. Each call does
only a constant number of passes plus bounded-size sorts outside recursion. -/
theorem selection_linear (xs : List Nat) (i : Nat) (valid : i < xs.length) :
    Rank xs i (select xs i).1 ∧ xs.length ≤ (select xs i).2 ∧
      (select xs i).2 ≤ 20*xs.length :=
  run_correct _ _ _ (Nat.le_refl _) valid

theorem median_linear (xs : List Nat) (h : 0 < xs.length) :
    let i := (xs.length-1)/2
    Rank xs i (select xs i).1 ∧ xs.length ≤ (select xs i).2 ∧
      (select xs i).2 ≤ 20*xs.length :=
  selection_linear _ _ (by omega)

private theorem ordered_rank (xs : List Nat) (i p q : Nat)
    (hp : Rank xs i p) (hq : Rank xs i q) : q ≤ p := by
  apply Nat.le_of_not_gt
  intro lt
  have eq : upto p (below q xs) = upto p xs := by
    unfold upto below
    rw [List.filter_filter]
    apply List.filter_congr; intro x _; simp; omega
  have h : (upto p (below q xs)).length ≤ (below q xs).length := List.length_filter_le _ _
  rw [eq] at h
  unfold Rank at hp hq
  omega

theorem Rank.unique {xs : List Nat} {i p q : Nat}
    (hp : Rank xs i p) (hq : Rank xs i q) : p = q :=
  Nat.le_antisymm (ordered_rank _ _ _ _ hq hp) (ordered_rank _ _ _ _ hp hq)

/-- Tied ranks and an incomplete final group. -/
example : (select [9,1,7,3,3,4,0,9] 3).1 = 3 := by
  exact (selection_linear _ _ (by decide)).1.unique (by unfold Rank; decide)

end Algorithmics.DivideConquer.Selection
