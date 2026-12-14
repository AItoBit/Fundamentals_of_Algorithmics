import Mathlib.Tactic

/-! # §6.6.2. Unit jobs with deadlines and profits

Feasibility is tested by counting the jobs due by each integral time.
If an insertion displaces a job in a competing schedule, we can always
displace the earliest-due job outside the common prefix. -/
namespace Fundamentals.Deadlines
open Finset
variable {J : Type} [DecidableEq J] (d : J → ℕ) (g : J → ℕ)

def due (A : Finset J) (t : ℕ) := A.filter fun j => d j ≤ t

def Feasible (A : Finset J) := ∀ t, (due d A t).card ≤ t

omit [DecidableEq J] in
theorem subset {A B : Finset J} (h : A ⊆ B) (ok : Feasible d B) : Feasible d A :=
  fun t => (card_le_card (filter_subset_filter _ h)).trans (ok t)

/-- A list starts immediately after time s. -/
def OnTime (s : ℕ) : List J → Prop
  | [] => True
  | j :: l => s < d j ∧ OnTime (s+1) l

theorem necessary {l : List J} {s : ℕ} (ok : OnTime d s l) (t : ℕ) :
    (due d l.toFinset t).card ≤ t - s := by
  induction l generalizing s with
  | nil => simp [due]
  | cons j l ih =>
    rw [OnTime] at ok
    have h := ih ok.2
    rw [List.toFinset_cons]
    by_cases hj : d j ≤ t
    · unfold due at *
      rw [filter_insert, if_pos hj]
      exact (card_insert_le _ _).trans (by omega)
    · simpa [due, filter_insert, hj] using (h.trans (show t - (s+1) ≤ t - s by omega))

theorem sufficient {l : List J} {s : ℕ} (nd : l.Nodup)
    (sorted : l.Pairwise (fun i j => d i ≤ d j))
    (ok : ∀ t, (due d l.toFinset t).card ≤ t - s) : OnTime d s l := by
  induction l generalizing s with
  | nil => trivial
  | cons j l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨earliest,sorted⟩ := List.pairwise_cons.mp sorted
    have early (t) (h : d j ≤ t) : (due d l.toFinset t).card + 1 ≤ t - s := by
      have hh := ok t
      have notin : j ∉ due d l.toFinset t :=
        fun e => fresh (List.mem_toFinset.mp (mem_filter.mp e).1)
      unfold due at *
      rwa [List.toFinset_cons,filter_insert,if_pos h,card_insert_of_notMem notin] at hh
    rw [OnTime]
    refine ⟨by have := early (d j) le_rfl; omega, ih nd sorted ?_⟩
    intro t
    by_cases h : d j ≤ t
    · have := early t h
      omega
    · have empty : due d l.toFinset t = ∅ := by
        apply eq_empty_of_forall_notMem
        intro k hk
        obtain ⟨mem,le⟩ := mem_filter.mp hk
        exact h ((earliest _ (List.mem_toFinset.mp mem)).trans le)
      simp [empty]

/-- Lemma 6.6.2. An arbitrary feasible ordering can be replaced by any
deadline-sorted ordering of the same distinct jobs. -/
theorem earliest_deadline {l : List J} (nd : l.Nodup)
    (sorted : l.Pairwise (fun i j => d i ≤ d j)) :
    (∃ r, l.Perm r ∧ OnTime d 0 r) ↔ OnTime d 0 l := by
  constructor
  · rintro ⟨r,hp,hr⟩
    apply sufficient d nd sorted
    have e : l.toFinset = r.toFinset := by ext j; simp only [List.mem_toFinset, hp.mem_iff]
    rw [e]
    exact necessary d hr
  · exact fun h => ⟨l, .refl _, h⟩

/-- The counting predicate used in the optimization theorem is equivalent
to the existence of an actual ordering that finishes each job in time. -/
theorem realizable (A : Finset J) :
    Feasible d A ↔ ∃ l : List J, l.Nodup ∧ l.toFinset = A ∧ OnTime d 0 l := by
  constructor
  · intro h
    let le := fun i j : J => decide (d i ≤ d j)
    let l := A.toList.mergeSort le
    have perm : l.Perm A.toList := List.mergeSort_perm _ _
    have nd : l.Nodup := perm.nodup_iff.mpr A.nodup_toList
    have eq : l.toFinset = A := by
      ext j
      simp only [List.mem_toFinset, perm.mem_iff, mem_toList]
    refine ⟨l,nd,eq,sufficient d nd ?_ ?_⟩
    · have hp := List.sorted_mergeSort (le := le)
        (by simp [le]; omega) (by simp [le]; omega) A.toList
      simpa [l,le] using hp
    · intro t
      simpa [eq] using h t
  · rintro ⟨l,_,rfl,h⟩ t
    simpa using necessary d h t

/-- Swap an outside job for a feasible candidate. -/
theorem replace_job {A B : Finset J} {x : J} (hB : Feasible d B)
    (hA : Feasible d (insert x A)) (extra : (B \ A).Nonempty) :
    ∃ y ∈ B \ A, Feasible d (insert x (B.erase y)) := by
  obtain ⟨y,hy,least⟩ := exists_min_image (B \ A) d extra
  refine ⟨y,hy,fun t => ?_⟩
  by_cases h : d y ≤ t
  · have mem : y ∈ due d B t := mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩
    have sub : due d (insert x (B.erase y)) t ⊆ insert x ((due d B t).erase y) := by
      intro i hi
      obtain ⟨hi,le⟩ := mem_filter.mp hi
      rcases mem_insert.mp hi with rfl|e
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp e).1,
          mem_filter.mpr ⟨(mem_erase.mp e).2,le⟩⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      ((card_erase_add_one mem).le.trans (hB t)))
  · apply le_trans _ (hA t)
    apply card_le_card
    intro i hi
    obtain ⟨hi,le⟩ := mem_filter.mp hi
    refine mem_filter.mpr ⟨?_,le⟩
    rcases mem_insert.mp hi with rfl|e
    · exact mem_insert_self _ _
    · apply mem_insert_of_mem
      by_contra hn
      exact h ((least i (mem_sdiff.mpr ⟨(mem_erase.mp e).2,hn⟩)).trans le)

def Available (U A : Finset J) (x : J) :=
  x ∈ U ∧ x ∉ A ∧ Feasible d (insert x A)

/-- A run ends exactly when there is no feasible extension. Skipping a
rejected job forever is sound by the hereditary property above. -/
inductive Run (U : Finset J) : Finset J → Finset J → Prop where
  | stop {A} : (∀ x, ¬Available d U A x) → Run U A A
  | step {A Z x} : Available d U A x →
      (∀ y, Available d U A y → g y ≤ g x) →
      Run U (insert x A) Z → Run U A Z

theorem exists_run {U A : Finset J} (sub : A ⊆ U) : ∃ Z, Run d g U A Z := by
  classical
  by_cases ex : ∃ x, Available d U A x
  · let pool := U.filter (Available d U A)
    obtain ⟨x,hx⟩ := ex
    obtain ⟨y,hy,top⟩ := exists_max_image pool g ⟨x,mem_filter.mpr ⟨hx.1,hx⟩⟩
    have ok := (mem_filter.mp hy).2
    obtain ⟨Z,hZ⟩ := exists_run (insert_subset ok.1 sub)
    exact ⟨Z,.step ok (fun z hz => top z (mem_filter.mpr ⟨hz.1,hz⟩)) hZ⟩
  · exact ⟨A,.stop (not_exists.mp ex)⟩
termination_by U.card - A.card
decreasing_by
  have h := card_le_card (insert_subset ok.1 sub)
  rw [card_insert_of_notMem ok.2.1] at h ⊢
  omega

theorem dominates {U A Z : Finset J} (run : Run d g U A Z) (B : Finset J)
    (inc : A ⊆ B) (sub : B ⊆ U) (good : Feasible d B) :
    ∑ i ∈ B, g i ≤ ∑ i ∈ Z, g i := by
  induction run generalizing B with
  | @stop A done =>
    have h : B ⊆ A := by
      intro x hx
      by_contra hn
      exact done x ⟨sub hx,hn,subset d (insert_subset hx inc) good⟩
    rw [Subset.antisymm inc h]
  | @step A Z x avail top _ ih =>
    by_cases h : x ∈ B
    · exact ih B (insert_subset h inc) sub good
    by_cases he : (B \ A).Nonempty
    · obtain ⟨y,hy,ok⟩ := replace_job d good avail.2.2 he
      obtain ⟨yb,ya⟩ := mem_sdiff.mp hy
      have gain := top y ⟨sub yb,ya,subset d (insert_subset yb inc) good⟩
      have small : A ⊆ B.erase y := fun j hj =>
        mem_erase.mpr ⟨fun eq => ya (eq ▸ hj),inc hj⟩
      refine le_trans ?_ (ih _ (insert_subset_insert _ small)
        (insert_subset avail.1 ((erase_subset y B).trans sub)) ok)
      rw [sum_insert (fun e => h (mem_of_mem_erase e)), ← add_sum_erase B g yb]
      exact Nat.add_le_add_right gain _
    · have ba : B ⊆ A := fun j hj => by
        by_contra hn
        exact he ⟨j,mem_sdiff.mpr ⟨hj,hn⟩⟩
      refine le_trans ?_ (ih _ (Subset.refl _) (insert_subset avail.1 (inc.trans sub)) avail.2.2)
      exact sum_le_sum_of_subset (ba.trans (subset_insert _ _))

/-- Theorem 6.6.3. Every greedy result is feasible and profit-maximizing. -/
theorem optimal {U Z : Finset J} (run : Run d g U ∅ Z) :
    Z ⊆ U ∧ Feasible d Z ∧
    ∀ B ⊆ U, Feasible d B → ∑ i ∈ B, g i ≤ ∑ i ∈ Z, g i := by
  have preserve {A W} (r : Run d g U A W) (sub : A ⊆ U) (ok : Feasible d A) :
      W ⊆ U ∧ Feasible d W := by
    induction r with
    | stop => exact ⟨sub,ok⟩
    | step h _ _ ih => exact ih (insert_subset h.1 sub) h.2.2
  obtain ⟨sub,ok⟩ := preserve run (empty_subset _) (by intro t; simp [due])
  exact ⟨sub,ok,fun B => dominates d g run B (empty_subset _)⟩

end Fundamentals.Deadlines
