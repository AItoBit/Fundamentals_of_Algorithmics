import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Nat

/-! # §11.7 Parallel merging with a helper array
Distinct keys make a sorted array equivalent to a finite set with its
induced order. A block lies in one gap of the helper exactly when no
helper key separates two of its keys, including the endpoints.
-/

namespace Algorithmics.ParallelMerge

variable {X : Type*} [LinearOrder X]

/-- Cross-rank, with invisible item of rank zero. -/
def rank (J : Finset X) (x : X) := (J.filter fun y => y ≤ x).card

theorem rank_mono (J : Finset X) : Monotone (rank J) := by
  intro x y h
  apply Finset.card_le_card
  intro a ha
  obtain ⟨ha, he⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨ha, he.trans h⟩

/-- Compute the output position from the two input ranks. -/
theorem rank_merge {J K : Finset X} (hd : Disjoint J K) (x : X) :
    rank (J ∪ K) x = rank J x + rank K x := by
  unfold rank
  rw [Finset.filter_union]
  exact Finset.card_union_of_disjoint
    (hd.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))

def Gap (L S : Finset X) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ L, x ≤ z → z ≤ y → False

def Covers (L J : Finset X) := ∀ S ⊆ J, Gap L S → S.card ≤ 3

theorem Gap.subset {L S T : Finset X} (h : Gap L S) (ht : T ⊆ S) : Gap L T :=
  fun _ hx _ hy => h _ (ht hx) _ (ht hy)

/-- §11.7.2. At most six keys need to be merged per helper interval. -/
theorem merge_with_help {L J K : Finset X} (hj : Covers L J) (hk : Covers L K)
    {S : Finset X} (hs : S ⊆ J ∪ K) (hg : Gap L S) : S.card ≤ 6 := by
  have ha := hj (S ∩ J) Finset.inter_subset_right (hg.subset Finset.inter_subset_left)
  have hb := hk (S ∩ K) Finset.inter_subset_right (hg.subset Finset.inter_subset_left)
  have hu : S ⊆ (S ∩ J) ∪ (S ∩ K) := by
    intro x hx
    rcases Finset.mem_union.mp (hs hx) with hj|hk
    · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hj⟩)
    · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hx,hk⟩)
  exact (Finset.card_le_card hu).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))

/-- Zero-based index of an array member. -/
noncomputable def index (J : Finset X) (x : X) : ℕ :=
  if h : x ∈ J then ((J.orderIsoOfFin rfl).symm ⟨x,h⟩).val else 0

private theorem index_le {J : Finset X} {x y : X} (hx : x ∈ J) (hy : y ∈ J) :
    index J x ≤ index J y ↔ x ≤ y := by
  rw [index, index, dif_pos hx, dif_pos hy]
  exact (J.orderIsoOfFin rfl).symm.le_iff_le

/-- Every fourth position, counting from one. -/
noncomputable def sample (J : Finset X) := J.filter fun x => (index J x + 1) % 4 = 0

theorem sample_covers (J : Finset X) : Covers (sample J) J := by
  intro S hs hg
  by_contra! h
  have hn := Finset.card_pos.mp (show 0 < S.card by omega)
  let a := S.min' hn
  let b := S.max' hn
  have ha : a ∈ S := S.min'_mem hn
  have hb : b ∈ S := S.max'_mem hn
  have hc : S.card ≤ (Finset.Icc (index J a) (index J b)).card := by
    apply Finset.card_le_card_of_injOn (index J)
    · intro x hx
      exact Finset.mem_Icc.mpr
        ⟨(index_le (hs ha) (hs hx)).mpr (S.min'_le x hx),
         (index_le (hs hx) (hs hb)).mpr (S.le_max' x hx)⟩
    · intro x hx y hy he
      exact le_antisymm ((index_le (hs hx) (hs hy)).mp he.le)
        ((index_le (hs hy) (hs hx)).mp he.ge)
  rw [Nat.card_Icc] at hc
  let k := index J a / 4 * 4 + 3
  have h₁ : index J a ≤ k := by dsimp [k]; omega
  have h₂ : k ≤ index J b := by dsimp [k]; omega
  have h₃ : index J b < J.card := by
    rw [index, dif_pos (hs hb)]
    exact Fin.isLt _
  let i : Fin J.card := ⟨k, h₂.trans_lt h₃⟩
  let z := J.orderIsoOfFin rfl i
  have he : index J z.val = k := by
    rw [index, dif_pos z.property]
    exact congrArg Fin.val ((J.orderIsoOfFin rfl).symm_apply_apply i)
  have hz : z.val ∈ sample J := by
    apply Finset.mem_filter.mpr
    refine ⟨z.property, ?_⟩
    rw [he]; dsimp [k]; omega
  exact hg a ha b hb z.val hz
    ((index_le (hs ha) z.property).mp (by rwa [he]))
    ((index_le z.property (hs hb)).mp (by rwa [he]))

/-- Problem 11.19. Separate covers need not remain a cover after merging. -/
theorem separate_covers :
    ∃ J K L M : Finset ℕ, Covers L J ∧ Covers M K ∧ ¬ Covers (L ∪ M) (J ∪ K) := by
  refine ⟨{1,2},{3,4},{9},{10}, ?_, ?_, ?_⟩
  · intro S hs _
    exact (Finset.card_le_card hs).trans (by decide)
  · intro S hs _
    exact (Finset.card_le_card hs).trans (by decide)
  · intro h
    have hc := h _ (Finset.Subset.refl _) (by
      intro x _ y hy z hz _ hzy
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy hz
      omega)
    exact (by decide : ¬ (({1,2} ∪ {3,4} : Finset ℕ).card ≤ 3)) hc

end Algorithmics.ParallelMerge
