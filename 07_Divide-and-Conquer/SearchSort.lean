import Std

/-! # §§7.3–7.4 • Binary search and comparison sorting

Indices are zero-based. The half-open interval [lo,hi) permits empty input
and insertion after the last item without reading a sentinel.
-/

namespace Algorithmics.DivideConquer

/-- §7.3. The second component counts probes. The caller supplies a depth
bound, which is proved sufficient by the shrinking interval invariant. -/
def binRec (T : Nat → Int) (x : Int) (lo hi : Nat) : Nat → Nat × Nat
  | 0 => (lo,0)
  | k+1 =>
    if lo < hi then
      let mid := (lo+hi)/2
      let r := if T mid < x then binRec T x (mid+1) hi k else binRec T x lo mid k
      (r.1,r.2+1)
    else (lo,0)

def Ordered (T : Nat → Int) (n : Nat) :=
  ∀ i j, i ≤ j → j < n → T i ≤ T j

/-- All strict predecessors lie before the result, including when x
is absent or when several copies occur. -/
def InsertionPoint (T : Nat → Int) (n : Nat) (x : Int) (i : Nat) :=
  i ≤ n ∧ ∀ j, j < n → (T j < x ↔ j < i)

private theorem stationary (T : Nat → Int) (n lo hi : Nat) (x : Int)
    (bounds : lo ≤ hi) (endBound : hi ≤ n) (empty : hi ≤ lo)
    (left : ∀ j, j < lo → T j < x) (right : ∀ j, hi ≤ j → j < n → x ≤ T j) :
    InsertionPoint T n x lo := by
  refine ⟨by omega, fun j hj => ⟨fun h => ?_, left j⟩⟩
  by_cases h' : hi ≤ j
  · have := right j h' hj; omega
  omega

theorem binRec_correct (T : Nat → Int) (n : Nat) (sorted : Ordered T n)
    (x : Int) (lo hi k : Nat) (bounds : lo ≤ hi) (endBound : hi ≤ n)
    (width : hi-lo < 2^k)
    (left : ∀ j, j < lo → T j < x) (right : ∀ j, hi ≤ j → j < n → x ≤ T j) :
    InsertionPoint T n x (binRec T x lo hi k).1 ∧ (binRec T x lo hi k).2 ≤ k := by
  induction k generalizing lo hi with
  | zero =>
    rw [binRec]
    exact ⟨stationary _ _ _ _ _ bounds endBound (by omega) left right, Nat.le_refl _⟩
  | succ k ih =>
    rw [binRec]
    split
    · rw [Nat.pow_succ] at width
      let m := (lo+hi)/2
      have hm : lo ≤ m ∧ m < hi := by unfold m; omega
      by_cases test : T m < x
      · have left' : ∀ j, j < m+1 → T j < x :=
          fun j h => Int.lt_of_le_of_lt (sorted j m (by omega) (by omega)) test
        have h := ih (m+1) hi (by omega) endBound (by unfold m; omega) left' right
        simp only [show T ((lo+hi)/2) < x from test, if_true]
        exact ⟨h.1,Nat.succ_le_succ h.2⟩
      · have right' : ∀ j, m ≤ j → j < n → x ≤ T j :=
          fun j h hn => Int.le_trans (by omega : x ≤ T m) (sorted m j h hn)
        have h := ih lo m hm.1 (by omega) (by unfold m; omega) left right'
        simp only [show ¬ T ((lo+hi)/2) < x from test, if_false]
        exact ⟨h.1,Nat.succ_le_succ h.2⟩
    · exact ⟨stationary _ _ _ _ _ bounds endBound (by omega) left right, Nat.zero_le _⟩

def binSearch (T : Nat → Int) (n : Nat) (x : Int) :=
  binRec T x 0 n (n.log2+1)

theorem binSearch_correct (T : Nat → Int) (n : Nat) (sorted : Ordered T n) (x : Int) :
    InsertionPoint T n x (binSearch T n x).1 ∧ (binSearch T n x).2 ≤ n.log2+1 :=
  binRec_correct _ _ sorted _ _ _ _ (Nat.zero_le _) (Nat.le_refl _)
    Nat.lt_log2_self (by intro j h; omega) (by intro j h h'; omega)

/-- Figure 7.1. The first 12 has zero-based index 7. -/
example : (binSearch (fun i => ([-5,-2,0,3,8,8,9,12,12,26,31] : List Int)[i]!) 11 12).1 = 7 := by
  decide
example (T : Nat → Int) (x : Int) : binSearch T 0 x = (0,0) := by rfl

/-- §7.4. Sorting correctness includes multiplicities. -/
def Sorts (xs ys : List Nat) := ys.Perm xs ∧ ys.Pairwise (· ≤ ·)

def mergeSort (xs : List Nat) := xs.mergeSort (fun a b => decide (a ≤ b))

theorem mergeSort_correct (xs : List Nat) : Sorts xs (mergeSort xs) := by
  refine ⟨List.mergeSort_perm _ _, ?_⟩
  have h := List.sorted_mergeSort (le := fun a b : Nat => decide (a ≤ b))
    (by simp; omega) (by simp; omega) xs
  simpa [mergeSort] using h

private def lessPart (p : Nat) (xs : List Nat) := xs.filter (· < p)
private def restPart (p : Nat) (xs : List Nat) := xs.filter (fun x => !(x < p))

/-- §7.4.2. Functional two-way partition. The head pivot is left out of
both recursive calls, so each input is strictly smaller, even on equal keys. -/
def quickSort : List Nat → List Nat
  | [] => []
  | p :: xs =>
    quickSort (lessPart p xs) ++ p :: quickSort (restPart p xs)
termination_by xs => xs.length
decreasing_by all_goals first | unfold lessPart | unfold restPart
              all_goals exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem quickSort_correct (xs : List Nat) : Sorts xs (quickSort xs) := by
  induction xs using quickSort.induct with
  | case1 => simp [Sorts,quickSort]
  | case2 p xs hl hr =>
    rw [quickSort]
    unfold lessPart at hl
    unfold restPart at hr
    obtain ⟨pl,sl⟩ := hl
    obtain ⟨pr,sr⟩ := hr
    constructor
    · exact (pl.append (pr.cons p)).trans
        (List.perm_middle.trans ((List.filter_append_perm (· < p) xs).cons p))
    have upper : ∀ y ∈ quickSort (restPart p xs), p ≤ y := by
      intro y hy
      have := (List.mem_filter.mp (pr.mem_iff.mp hy)).2
      simp at this
      exact this
    apply List.pairwise_append.mpr
    refine ⟨sl,List.pairwise_cons.mpr ⟨upper,sr⟩,?_⟩
    intro x hx y hy
    have low := (List.mem_filter.mp (pl.mem_iff.mp hx)).2
    simp at low
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    · have := upper y hy; omega

/-- §7.4.2. Triangular comparison count of repeatedly selecting an extreme. -/
def badQuickCost : Nat → Nat
  | 0 => 0
  | n+1 => badQuickCost n + n

theorem badQuickCost_exact (n : Nat) : 2*badQuickCost n + n = n^2 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [badQuickCost]; grind

end Algorithmics.DivideConquer
