import Mathlib.Data.Real.GoldenRatio

/-! Chapter 8, §8.5. Floyd's algorithm with arbitrary pivot order.
Finite lengths are natural numbers and the top element represents infinity.
The initial diagonal may be set to zero to include length-zero walks. -/
namespace Algorithmics.Dynamic

abbrev Length := WithTop ℕ
abbrev Dist (V : Type) := V → V → Length

variable {V : Type}

/-- Join two walks at any of the permitted intermediate vertices.
Repeated visits are allowed. -/
inductive Walk (L : Dist V) (ks : List V) : V → V → ℕ → Prop
  | edge {i j : V} {d : ℕ} : L i j = d → Walk L ks i j d
  | via {i k j : V} {a b : ℕ} : k ∈ ks →
      Walk L ks i k a → Walk L ks k j b → Walk L ks i j (a+b)

theorem Walk.extend {L : Dist V} {ks : List V} {i j : V} {d : ℕ}
    (h : Walk L ks i j d) (k : V) : Walk L (k::ks) i j d := by
  induction h with
  | edge he => exact .edge he
  | via hk _ _ ha hb => exact .via (List.mem_cons_of_mem k hk) ha hb

def relax (D : Dist V) (k : V) : Dist V :=
  fun i j => min (D i j) (D i k + D k j)

def floyd (L : Dist V) : List V → Dist V
  | [] => L
  | k :: ks => relax (floyd L ks) k

/-- Neither the pivot row nor the pivot column needs a saved copy. -/
theorem pivot_unchanged (D : Dist V) (k i : V) :
    relax D k i k = D i k ∧ relax D k k i = D k i :=
  ⟨min_eq_left le_self_add, min_eq_left le_add_self⟩

def ClosedAt (D : Dist V) (k : V) := ∀ i j, D i j ≤ D i k + D k j

/-- Once a triangle inequality holds at a pivot, later pivots preserve it.
The last case removes a nonnegative detour from k to u and back. -/
theorem relax_closed {D : Dist V} {u : V} (h : ClosedAt D u) (k : V) :
    ClosedAt (relax D k) u := by
  intro i j
  unfold relax
  rw [← min_add_add_right, ← min_add_add_left, ← min_add_add_left]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_)
  · exact (min_le_left _ _).trans (h i j)
  · apply (min_le_right _ _).trans
    rw [← add_assoc]
    exact add_le_add (h i k) le_rfl
  · apply (min_le_right _ _).trans
    rw [add_assoc]
    exact add_le_add le_rfl (h k j)
  · exact (min_le_right _ _).trans (add_le_add le_self_add le_add_self)

theorem floyd_closed (L : Dist V) (ks : List V) (u : V) (hu : u ∈ ks) :
    ClosedAt (floyd L ks) u := by
  induction ks with
  | nil => simp at hu
  | cons k ks ih =>
    rw [floyd]
    rcases List.mem_cons.mp hu with rfl | hu
    · intro i j
      rw [(pivot_unchanged _ _ i).1, (pivot_unchanged _ _ j).2]
      exact min_le_right _ _
    · exact relax_closed (ih hu) k

theorem floyd_direct (L : Dist V) (ks : List V) (i j : V) :
    floyd L ks i j ≤ L i j := by
  induction ks with
  | nil => exact le_rfl
  | cons k ks ih => exact (min_le_left _ _).trans ih

theorem floyd_lower {L : Dist V} {ks : List V} {i j : V} {n : ℕ}
    (h : Walk L ks i j n) : floyd L ks i j ≤ n := by
  induction h with
  | edge he => rw [← he]; exact floyd_direct _ _ _ _
  | via hk _ _ ha hb =>
    rw [Nat.cast_add]
    exact (floyd_closed _ _ _ hk _ _).trans (add_le_add ha hb)

theorem floyd_attained (L : Dist V) (ks : List V) (i j : V) (n : ℕ)
    (h : floyd L ks i j = n) : Walk L ks i j n := by
  induction ks generalizing i j n with
  | nil => exact .edge h
  | cons k ks ih =>
    rw [floyd, relax] at h
    rcases min_choice (floyd L ks i j) (floyd L ks i k + floyd L ks k j) with he | he
    · exact (ih i j n (he.symm.trans h)).extend k
    · have eq := he.symm.trans h
      have hfin : floyd L ks i k + floyd L ks k j ≠ ⊤ := by rw [eq]; exact WithTop.coe_ne_top
      rw [ne_eq, WithTop.add_eq_top, not_or] at hfin
      obtain ⟨a, ha⟩ := WithTop.ne_top_iff_exists.mp hfin.1
      obtain ⟨b, hb⟩ := WithTop.ne_top_iff_exists.mp hfin.2
      rw [← ha, ← hb, ← WithTop.coe_add] at eq
      have hn : a+b = n := WithTop.coe_eq_coe.mp eq
      subst n
      exact .via (by simp : k ∈ k::ks) ((ih _ _ a ha.symm).extend k)
        ((ih _ _ b hb.symm).extend k)

theorem floyd_optimal (L : Dist V) (ks : List V) (i j : V) (n : ℕ) :
    floyd L ks i j = n ↔ Walk L ks i j n ∧ ∀ d, Walk L ks i j d → n ≤ d := by
  constructor
  · intro h
    exact ⟨floyd_attained _ _ _ _ _ h, fun d hd =>
      by have hh := floyd_lower hd; rw [h] at hh; exact_mod_cast hh⟩
  · rintro ⟨h, hmin⟩
    have hlo := floyd_lower h
    have hf : floyd L ks i j ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hlo
    obtain ⟨d,hd⟩ := WithTop.ne_top_iff_exists.mp hf
    exact le_antisymm hlo ((WithTop.coe_le_coe.mpr (hmin d (floyd_attained _ _ _ _ _ hd.symm))).trans hd.le)

/-- Problem 8.18. Boolean transitive closure. Start with only actual arcs
for paths with at least one edge, or include diagonal entries for reflexivity. -/
def warshall (A : V → V → Bool) : List V → V → V → Bool
  | [], i, j => A i j
  | k::ks, i, j => warshall A ks i j || (warshall A ks i k && warshall A ks k j)

theorem warshall_iff (L : Dist V) (ks : List V) (i j : V) :
    warshall (fun a b => decide (L a b ≠ ⊤)) ks i j = true ↔ ∃ n, Walk L ks i j n := by
  have lemma₁ : ∀ s i j, warshall (fun a b => decide (L a b ≠ ⊤)) s i j = true ↔
      floyd L s i j ≠ ⊤ := by
    intro s
    induction s with
    | nil => simp [warshall, floyd]
    | cons k s ih =>
      intro a b
      simp only [warshall, Bool.or_eq_true, Bool.and_eq_true, ih, floyd, relax,
        ne_eq, min_eq_top, WithTop.add_eq_top]
      tauto
  rw [lemma₁]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
    exact ⟨n, floyd_attained _ _ _ _ _ hn.symm⟩
  · rintro ⟨n,hn⟩
    exact ne_top_of_le_ne_top WithTop.coe_ne_top (floyd_lower hn)

end Algorithmics.Dynamic
