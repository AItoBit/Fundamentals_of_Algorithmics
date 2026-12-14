import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Order.Interval.Finset.Nat

/-! # §6.6.2 • Latest free slots (Lemma 6.6.4)

Jobs are presented in arbitrary order, with no repetitions. A successful
schedule lists their assigned times in that same order. The proof generalizes
the prefix-capacity criterion to an arbitrary finite set of remaining times.
-/

namespace Fundamentals.LateSlots

open Finset
variable {J : Type} (d : J → ℕ)

def available (free : Finset ℕ) (t : ℕ) := free.filter (· ≤ t)

/-- Pick the latest eligible time. Failure is explicit and propagates. -/
def schedule : List J → Finset ℕ → Option (List ℕ)
  | [], _ => some []
  | j :: jobs, free =>
    if h : (available free (d j)).Nonempty then
      let s := (available free (d j)).max' h
      (schedule jobs (free.erase s)).map (s :: ·)
    else none

/-- Each slot belongs to the free set, meets its deadline, and is
removed before scheduling the remaining jobs. -/
def Valid : List J → Finset ℕ → List ℕ → Prop
  | [], _, [] => True
  | j :: jobs, free, t :: ts => t ∈ free ∧ t ≤ d j ∧ Valid jobs (free.erase t) ts
  | _, _, _ => False

theorem schedule_valid {jobs : List J} {free : Finset ℕ} {times : List ℕ}
    (h : schedule d jobs free = some times) : Valid d jobs free times := by
  induction jobs generalizing free times with
  | nil => simp [schedule] at h; subst times; trivial
  | cons j jobs ih =>
    rw [schedule] at h
    split at h
    · rename_i ok
      obtain ⟨ts,hs,rfl⟩ := Option.map_eq_some_iff.mp h
      have chosen := mem_filter.mp (max'_mem (available free (d j)) ok)
      exact ⟨chosen.1,chosen.2,ih hs⟩
    · contradiction

/-- A valid witness assigns exactly one distinct free time per job. -/
theorem valid_slots {jobs : List J} {free : Finset ℕ} {times : List ℕ}
    (h : Valid d jobs free times) :
    times.length = jobs.length ∧ times.Nodup ∧ ∀ t ∈ times, t ∈ free := by
  induction jobs generalizing free times with
  | nil =>
    cases times with
    | nil => simp
    | cons => exact False.elim h
  | cons j jobs ih =>
    cases times with
    | nil => exact False.elim h
    | cons t ts =>
      obtain ⟨ht,_,hs⟩ := h
      obtain ⟨len,nd,sub⟩ := ih hs
      refine ⟨congrArg Nat.succ len,List.nodup_cons.mpr ⟨?_,nd⟩,?_⟩
      · exact fun e => (mem_erase.mp (sub t e)).1 rfl
      · intro s mem
        rcases List.mem_cons.mp mem with rfl|e
        · exact ht
        · exact (mem_erase.mp (sub s e)).2

variable [DecidableEq J]

def Fits (A : Finset J) (free : Finset ℕ) :=
  ∀ t, (A.filter (fun j => d j ≤ t)).card ≤ (available free t).card

private theorem demand_inc {A : Finset J} {j : J} (fresh : j ∉ A) {t : ℕ} (h : d j ≤ t) :
    ((insert j A).filter (fun k => d k ≤ t)).card =
      (A.filter (fun k => d k ≤ t)).card + 1 := by
  rw [filter_insert,if_pos h,card_insert_of_notMem]
  exact fun e => fresh (mem_filter.mp e).1

private theorem capacity_dec {free : Finset ℕ} {s t : ℕ} (hs : s ∈ free) (h : s ≤ t) :
    (available (free.erase s) t).card + 1 = (available free t).card := by
  unfold available
  rw [filter_erase]
  exact card_erase_add_one (mem_filter.mpr ⟨hs,h⟩)

/-- The necessity direction does not depend on which free time was selected. -/
theorem valid_fits {jobs : List J} {free : Finset ℕ} {times : List ℕ}
    (h : Valid d jobs free times) : Fits d jobs.toFinset free := by
  induction jobs generalizing free times with
  | nil => intro t; simp
  | cons j jobs ih =>
    cases times with
    | nil => exact False.elim h
    | cons s ts =>
      obtain ⟨hs,le,rest⟩ := h
      intro t
      have cap := ih rest t
      rw [List.toFinset_cons,filter_insert]
      split
      · rename_i due
        have := capacity_dec hs (le.trans due)
        exact (card_insert_le _ _).trans (by omega)
      · exact cap.trans (card_le_card (filter_subset_filter _ (erase_subset s free)))

/-- The key step. For a cutoff between the chosen time and the deadline,
there are no additional free slots up to the deadline, by maximality.
The capacity inequality at the deadline therefore pays for the chosen slot. -/
private theorem preserve {A : Finset J} {j : J} {free : Finset ℕ}
    (fresh : j ∉ A) (ok : Fits d (insert j A) free)
    (existsSlot : (available free (d j)).Nonempty) :
    Fits d A (free.erase ((available free (d j)).max' existsSlot)) := by
  let s := (available free (d j)).max' existsSlot
  have hs : s ∈ available free (d j) := max'_mem _ _
  intro t
  change _ ≤ (available (free.erase s) t).card
  by_cases st : s ≤ t
  · have cost := capacity_dec (mem_filter.mp hs).1 st
    let u := max t (d j)
    have tu : t ≤ u := le_max_left _ _
    have ju : d j ≤ u := le_max_right _ _
    have cap := ok u
    rw [demand_inc d fresh ju] at cap
    have same : available free u ⊆ available free t := by
      intro r hr
      obtain ⟨hr,ru⟩ := mem_filter.mp hr
      refine mem_filter.mpr ⟨hr,?_⟩
      by_cases rt : r ≤ t
      · exact rt
      · have mem : r ∈ available free (d j) := mem_filter.mpr ⟨hr,by unfold u at ru; omega⟩
        exact (le_max' _ _ mem).trans st
    have early : A.filter (fun k => d k ≤ t) ⊆ A.filter (fun k => d k ≤ u) :=
      fun _ e => mem_filter.mpr ⟨(mem_filter.mp e).1,(mem_filter.mp e).2.trans tu⟩
    have := card_le_card same
    have := card_le_card early
    omega
  · have unchanged : available (free.erase s) t = available free t := by
      unfold available
      rw [filter_erase]
      exact erase_eq_of_notMem (fun e => st (mem_filter.mp e).2)
    rw [unchanged]
    exact (card_le_card (filter_subset_filter _ (subset_insert j A))).trans (ok t)

/-- Sufficiency, including an explicit schedule rather than a decision bit. -/
theorem fits_schedule {jobs : List J} {free : Finset ℕ} (nd : jobs.Nodup)
    (ok : Fits d jobs.toFinset free) : ∃ times, schedule d jobs free = some times := by
  induction jobs generalizing free with
  | nil => exact ⟨[],rfl⟩
  | cons j jobs ih =>
    rw [List.toFinset_cons] at ok
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    have f : j ∉ jobs.toFinset := fun e => fresh (List.mem_toFinset.mp e)
    have cap := ok (d j)
    rw [demand_inc d f le_rfl] at cap
    have existsSlot : (available free (d j)).Nonempty := card_pos.mp (by omega)
    obtain ⟨times,assigned⟩ := ih nd (preserve d f ok existsSlot)
    refine ⟨(available free (d j)).max' existsSlot :: times,?_⟩
    rw [schedule,dif_pos existsSlot]
    simp only [assigned,Option.map_some]

/-- Lemma 6.6.4. The left side is precisely the feasibility criterion of
§6.6.2. The right side performs latest-free placement inside slots 1 through n.
The order of the input list is arbitrary. -/
theorem latest_free_iff (jobs : List J) (nd : jobs.Nodup) :
    (∀ t, (jobs.toFinset.filter (fun j => d j ≤ t)).card ≤ t) ↔
      ∃ times, schedule d jobs (Icc 1 jobs.length) = some times := by
  have slots (t : ℕ) :
      (available (Icc 1 jobs.length) t).card = min jobs.length t := by
    have e : available (Icc 1 jobs.length) t = Icc 1 (min jobs.length t) := by
      ext s
      simp only [available,mem_filter,mem_Icc]
      omega
    rw [e,Nat.card_Icc]
    omega
  constructor
  · intro feasible
    apply fits_schedule d nd
    intro t
    rw [slots]
    exact le_min ((card_le_card (filter_subset _ _)).trans (List.toFinset_card_le _)) (feasible t)
  · rintro ⟨times,h⟩ t
    have ok := valid_fits d (schedule_valid d h) t
    rw [slots] at ok
    exact ok.trans (min_le_right _ _)

/-- Equivalent formulation starting from an arbitrary feasible assignment.
The initial free set may have gaps, so previously committed times are respected. -/
theorem valid_iff_scheduled (jobs : List J) (free : Finset ℕ) (nd : jobs.Nodup) :
    (∃ times, Valid d jobs free times) ↔
      ∃ times, schedule d jobs free = some times ∧ Valid d jobs free times := by
  constructor
  · rintro ⟨ts,ok⟩
    obtain ⟨out,h⟩ := fits_schedule d nd (valid_fits d ok)
    exact ⟨out,h,schedule_valid d h⟩
  · rintro ⟨times,_,valid⟩
    exact ⟨times,valid⟩

/-- Deadlines 2,1,2 compete for only two early slots. -/
example : schedule (fun j => min j 2) [2,1,3] (Icc 1 3) = none := by decide
example : schedule id [4,1,2] (Icc 1 3) = some [3,1,2] := by decide

end Fundamentals.LateSlots
