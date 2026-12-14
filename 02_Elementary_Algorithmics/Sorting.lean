import Std

/-! Chapter 2, §§2.4 and 2.7.2. Sorting natural keys with multiplicities.
The counters below measure specific loop bodies, independently of implementation
overheads such as persistent list allocation. -/

namespace Algorithmics.Elementary

def SortedOutput (xs ys : List Nat) : Prop :=
  ys.Perm xs ∧ ys.Pairwise (· ≤ ·)

/-- Total number of comparisons for successive scans of lengths n-1 down to 0. -/
def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

theorem pairs_exact (n : Nat) : 2 * pairs n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs, Nat.mul_add, Nat.mul_add (n+1), Nat.mul_one, Nat.add_mul, Nat.one_mul]
    omega

/-! §2.4. The sorted prefix is kept in reverse order, exposing the most
recent end of the array. Each shift moves exactly one strictly larger key. -/

def place (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then y :: place x ys else x :: y :: ys

def shifts (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => if x < y then shifts x ys + 1 else 0

theorem place_perm (x : Nat) (ys : List Nat) : (place x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    rw [place]
    split
    · exact (ih.cons y).trans (.swap x y ys)
    · exact .refl _

theorem place_desc (x : Nat) {ys : List Nat} (h : ys.Pairwise (· ≥ ·)) :
    (place x ys).Pairwise (· ≥ ·) := by
  induction ys with
  | nil => simp [place]
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp h
    rw [place]
    split
    · refine List.pairwise_cons.mpr ⟨?_, ih ht⟩
      intro z hz
      have hz' := (place_perm x ys).mem_iff.mp hz
      rcases List.mem_cons.mp hz' with rfl | hz'
      · omega
      · exact hy z hz'
    · refine List.pairwise_cons.mpr ⟨?_, h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · omega
      · have := hy z hz
        omega

/-- Process the elements of the original array from left to right. -/
def buildRev : List Nat → List Nat
  | [] => []
  | x :: xs => place x (buildRev xs)

def insertion (xs : List Nat) := (buildRev xs.reverse).reverse

theorem buildRev_correct (xs : List Nat) :
    (buildRev xs).Perm xs ∧ (buildRev xs).Pairwise (· ≥ ·) := by
  induction xs with
  | nil => exact ⟨.refl _, .nil⟩
  | cons x xs ih =>
    exact ⟨(place_perm x _).trans (ih.1.cons x), place_desc x ih.2⟩

theorem insertion_correct (xs : List Nat) : SortedOutput xs (insertion xs) := by
  obtain ⟨hp, hs⟩ := buildRev_correct xs.reverse
  exact ⟨(List.reverse_perm _).trans (hp.trans (List.reverse_perm _)),
    List.pairwise_reverse.mpr hs⟩

def shiftTotal : List Nat → Nat
  | [] => 0
  | x :: xs => shiftTotal xs + shifts x (buildRev xs)

def insertShifts (xs : List Nat) := shiftTotal xs.reverse

theorem shifts_le (x : Nat) (xs : List Nat) : shifts x xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons y ys ih => simp only [shifts, List.length_cons]; split <;> omega

theorem shifts_all (x : Nat) (xs : List Nat) (h : ∀ y ∈ xs, x < y) :
    shifts x xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    simp [shifts, h y (by simp), ih (fun z hz => h z (by simp [hz]))]

theorem shifts_none (x : Nat) (xs : List Nat) (h : ∀ y ∈ xs, y ≤ x) :
    shifts x xs = 0 := by
  cases xs with
  | nil => rfl
  | cons y ys => simp [shifts, Nat.not_lt.mpr (h y (by simp))]

theorem insertShifts_le (xs : List Nat) : insertShifts xs ≤ pairs xs.length := by
  unfold insertShifts
  rw [← List.length_reverse (as := xs)]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
    rw [shiftTotal, List.length_cons, pairs]
    exact Nat.add_le_add ih (Nat.le_trans (shifts_le _ _) (Nat.le_of_eq (buildRev_correct ys).1.length_eq))

theorem insertion_best {xs : List Nat} (h : xs.Pairwise (· ≤ ·)) :
    insertShifts xs = 0 := by
  have hh : xs.reverse.Pairwise (· ≥ ·) := List.pairwise_reverse.mpr h
  unfold insertShifts
  generalize xs.reverse = ys at *
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hh
    rw [shiftTotal, ih ht, shifts_none y _ (fun z hz =>
      hy z ((buildRev_correct ys).1.mem_iff.mp hz)), Nat.add_zero]

theorem insertion_worst {xs : List Nat} (h : xs.Pairwise (· > ·)) :
    insertShifts xs = pairs xs.length := by
  have hh : xs.reverse.Pairwise (· < ·) := List.pairwise_reverse.mpr h
  unfold insertShifts
  rw [← List.length_reverse (as := xs)]
  generalize xs.reverse = ys at *
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨hy, ht⟩ := List.pairwise_cons.mp hh
    rw [shiftTotal, ih ht, shifts_all y _ (fun z hz =>
      hy z ((buildRev_correct ys).1.mem_iff.mp hz)), (buildRev_correct ys).1.length_eq,
      List.length_cons, pairs]

/-! §2.4. A selection pass. Carry the original key and the best key so far.
On unwinding, the original key replaces the first minimum in its old slot.
The result includes the number of strict updates of the running minimum. -/

def scan (orig : Nat) (best : Nat) : List Nat → Nat × List Nat × Nat
  | [] => (best, [], 0)
  | y :: ys =>
    if y < best then
      let r := scan orig y ys
      (r.1, (if r.1 = y then orig else y) :: r.2.1, r.2.2 + 1)
    else
      let r := scan orig best ys
      (r.1, y :: r.2.1, r.2.2)

theorem scan_spec (o b : Nat) (xs : List Nat) :
    let r := scan o b xs
    r.1 ≤ b ∧ (∀ y ∈ xs, r.1 ≤ y) ∧
    (r.1 :: r.2.1).Perm ((if r.1 = b then b else o) :: xs) ∧
    r.2.2 ≤ xs.length := by
  induction xs generalizing b with
  | nil => simp [scan]
  | cons y ys ih =>
    rw [scan]
    split
    · rename_i h
      obtain ⟨hle, hmin, hp, hc⟩ := ih y
      simp only [List.mem_cons, List.length_cons, if_neg (show (scan o y ys).1 ≠ b by omega)]
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro z hz
        rcases hz with rfl | hz
        · exact hle
        · exact hmin _ hz
      · split
        · rename_i he
          rw [if_pos he] at hp
          exact (List.Perm.swap _ _ _).trans (hp.cons o)
        · rename_i he
          rw [if_neg he] at hp
          exact (List.Perm.swap _ _ _).trans ((hp.cons y).trans (.swap _ _ _))
    · obtain ⟨hle, hmin, hp, hc⟩ := ih b
      simp only [List.mem_cons, List.length_cons]
      refine ⟨hle, ?_, (List.Perm.swap _ _ _).trans ((hp.cons y).trans (.swap _ _ _)), by omega⟩
      intro z hz
      rcases hz with rfl | hz
      · omega
      · exact hmin _ hz

theorem pass_perm (x : Nat) (xs : List Nat) :
    ((scan x x xs).1 :: (scan x x xs).2.1).Perm (x :: xs) := by
  simpa using (scan_spec x x xs).2.2.1

theorem pass_length (x : Nat) (xs : List Nat) :
    (scan x x xs).2.1.length = xs.length :=
  Nat.succ.inj (pass_perm x xs).length_eq

/-- Output, key comparisons and strict minimum updates. -/
def selectStats : List Nat → List Nat × Nat × Nat
  | [] => ([], 0, 0)
  | x :: xs =>
    let r := scan x x xs
    let s := selectStats r.2.1
    (r.1 :: s.1, s.2.1 + xs.length, s.2.2 + r.2.2)
termination_by xs => xs.length
decreasing_by simp [pass_length]

def selection (xs : List Nat) := (selectStats xs).1

theorem selection_spec (xs : List Nat) :
    SortedOutput xs (selection xs) ∧ (selectStats xs).2.1 = pairs xs.length ∧
      (selectStats xs).2.2 ≤ pairs xs.length := by
  induction xs using selectStats.induct with
  | case1 => simp [SortedOutput, selection, selectStats, pairs]
  | case2 x xs r ih =>
    obtain ⟨⟨hp, hs⟩, he, hc⟩ := ih
    simp only [selection, r, pass_length] at hp hs he hc
    simp only [SortedOutput, selection, selectStats, List.length_cons, pairs]
    refine ⟨⟨(hp.cons _).trans (pass_perm _ _), List.pairwise_cons.mpr ⟨?_, hs⟩⟩,
      by rw [he], Nat.add_le_add hc (scan_spec x x xs).2.2.2⟩
    intro z hz
    have hz' := (pass_perm x xs).mem_iff.mp (List.mem_cons_of_mem _ (hp.mem_iff.mp hz))
    rcases List.mem_cons.mp hz' with rfl | hz'
    · exact (scan_spec _ _ _).1
    · exact (scan_spec _ _ _).2.1 _ hz'

/-- Problems 2.9–2.10. Count insertion shifts, selection comparisons and updates. -/
def profile (xs : List Nat) := (insertShifts xs, (selectStats xs).2)

theorem six_key_profiles :
    profile [1,2,3,4,5,6] = (0,15,0) ∧
    profile [6,5,4,3,2,1] = (15,15,9) ∧
    profile [1,1,1,1,1,1] = (0,15,0) := by
  simp [profile, selectStats, scan, insertShifts, shiftTotal, buildRev, place, shifts]

/-! §2.7.2. Counting sort for keys in 1..m. The counter function models
a mutable table extensionally. The cost theorem uses unit-cost table access. -/

def histogram : List Nat → Nat → Nat
  | [] => fun _ => 0
  | x :: xs => fun y => histogram xs y + if x = y then 1 else 0

theorem histogram_count (xs : List Nat) (k : Nat) : histogram xs k = xs.count k := by
  induction xs with
  | nil => simp [histogram]
  | cons x xs ih => simp [histogram, List.count_cons, ih]

def emit (table : Nat → Nat) : Nat → List Nat
  | 0 => []
  | m + 1 => emit table m ++ List.replicate (table (m + 1)) (m + 1)

def pigeonhole (m : Nat) (xs : List Nat) := emit (histogram xs) m

theorem emit_count (t : Nat → Nat) (m k : Nat) :
    (emit t m).count k = if 0 < k ∧ k ≤ m then t k else 0 := by
  induction m with
  | zero => simp [emit]; omega
  | succ m ih =>
    simp only [emit, List.count_append, List.count_replicate, ih, beq_iff_eq]
    split <;> split <;> split <;> first | omega | grind

theorem emit_sorted (t : Nat → Nat) (m : Nat) :
    (emit t m).Pairwise (· ≤ ·) := by
  induction m with
  | zero => exact .nil
  | succ m ih =>
    rw [emit, List.pairwise_append]
    refine ⟨ih, List.pairwise_replicate.mpr (.inr (Nat.le_refl _)), ?_⟩
    intro x hx y hy
    have hc : (emit t m).count x ≠ 0 := fun h => List.count_eq_zero.mp h hx
    rw [emit_count] at hc
    have := (List.mem_replicate.mp hy).2
    split at hc <;> omega

theorem pigeonhole_correct {m : Nat} {xs : List Nat} (h : ∀ x ∈ xs, 0 < x ∧ x ≤ m) :
    SortedOutput xs (pigeonhole m xs) := by
  refine ⟨List.perm_iff_count.mpr ?_, emit_sorted _ _⟩
  intro k
  rw [pigeonhole, emit_count, histogram_count]
  split
  · rfl
  · rename_i hk
    exact (List.count_eq_zero.mpr (fun hm => hk (h k hm))).symm

/-- Problem 2.17. Charge one per clear, increment, bucket visit and output.
The right constant depends only on the fixed key bound, as in the text. -/
def pigeonCost (m : Nat) (xs : List Nat) :=
  m + xs.length + m + (pigeonhole m xs).length

theorem pigeonCost_linear {m : Nat} {xs : List Nat} (h : ∀ x ∈ xs, 0 < x ∧ x ≤ m)
    (hne : 0 < xs.length) :
    pigeonCost m xs = 2*m + 2*xs.length ∧
    xs.length ≤ pigeonCost m xs ∧ pigeonCost m xs ≤ (2*m+2) * xs.length := by
  rw [pigeonCost, (pigeonhole_correct h).1.length_eq, Nat.add_mul]
  have := Nat.le_mul_of_pos_right (2*m) hne
  omega

end Algorithmics.Elementary
