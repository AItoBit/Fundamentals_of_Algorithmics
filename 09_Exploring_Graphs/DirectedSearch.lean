import Mathlib.Data.List.Dedup

/-! # §§9.4.1 and 9.5 • Topological order and shortest paths -/

namespace Brassard.ExploringGraphs.Directed

variable {V : Type}

/-- Prepending to reverse postorder is legal once all successors are listed. -/
inductive Ordered (g : V → List V) : List V → Prop where
  | nil : Ordered g []
  | cons {x xs} : Ordered g xs → x ∉ xs → (∀ y ∈ g x, y ∈ xs) → Ordered g (x :: xs)

theorem Ordered.nodup {g : V → List V} {xs : List V} (h : Ordered g xs) : xs.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | cons _ e _ ih => exact List.nodup_cons.mpr ⟨e,ih⟩

variable [DecidableEq V]

theorem Ordered.before {g : V → List V} {xs : List V} (h : Ordered g xs)
    {x y : V} (m : x ∈ xs) (e : y ∈ g x) :
    y ∈ xs ∧ xs.idxOf x < xs.idxOf y := by
  induction h with
  | nil => contradiction
  | @cons a as _ fresh done ih =>
    rcases List.mem_cons.mp m with eq | m
    · subst x
      have hy := done _ e
      have ne : a ≠ y := fun eq => fresh (eq.symm ▸ hy)
      rw [List.idxOf_cons_self,List.idxOf_cons_ne _ ne]
      exact ⟨List.mem_cons_of_mem _ hy, Nat.succ_pos _⟩
    · obtain ⟨hy, lt⟩ := ih m
      have n1 : a ≠ x := fun eq => fresh (eq.symm ▸ m)
      have n2 : a ≠ y := fun eq => fresh (eq.symm ▸ hy)
      rw [List.idxOf_cons_ne _ n1,List.idxOf_cons_ne _ n2]
      exact ⟨List.mem_cons_of_mem _ hy, Nat.succ_lt_succ lt⟩

/-- DFS writes the root after its children, accumulating in reverse order.
Fuel limits the nesting depth. A decreasing rank justifies the bound. -/
def visit (g : V → List V) : Nat → V → List V → List V
  | 0, _, acc => acc
  | f+1, x, acc =>
    if x ∈ acc then acc
    else x :: (g x).foldl (fun done y => visit g f y done) acc

def traverse (g : V → List V) (f : Nat) (starts acc : List V) :=
  starts.foldl (fun done y => visit g f y done) acc

structure Covers (g : V → List V) (r : V → Nat) (bound : Nat)
    (starts acc out : List V) : Prop where
  order : Ordered g out
  old : acc ⊆ out
  found : starts ⊆ out
  low : ∀ z ∈ out, z ∈ acc ∨ r z < bound

theorem traverse_spec (g : V → List V) (rank : V → Nat)
    (dec : ∀ x, ∀ y ∈ g x, rank y < rank x)
    (f b : Nat) (starts acc : List V) (o : Ordered g acc)
    (hb : b ≤ f) (small : ∀ x ∈ starts, rank x < b) :
    Covers g rank b starts acc (traverse g f starts acc) := by
  induction f generalizing starts acc b with
  | zero =>
    cases starts with
    | nil => exact ⟨o, .refl _, List.nil_subset _, fun _ m => .inl m⟩
    | cons x xs =>
      have := small x List.mem_cons_self
      omega
  | succ f ih =>
    induction starts generalizing acc with
    | nil => exact ⟨o, .refl _, List.nil_subset _, fun _ m => .inl m⟩
    | cons x xs rest =>
      have hx := small x List.mem_cons_self
      have v : Covers g rank b [x] acc (visit g (f+1) x acc) := by
        rw [visit]
        split
        next h =>
          exact ⟨o, .refl _, (by simpa using h), fun _ m => .inl m⟩
        next h =>
          have u := ih (rank x) (g x) acc o (by omega) (dec x)
          have ne : x ∉ traverse g f (g x) acc :=
            fun m => (u.low _ m).elim h (Nat.lt_irrefl _)
          refine ⟨.cons u.order ne u.found, List.subset_cons_of_subset _ u.old,
            (by simp), ?_⟩
          intro y hy
          rcases List.mem_cons.mp hy with rfl | m
          · exact .inr hx
          · exact (u.low y m).imp_right (fun k => Nat.lt_trans k hx)
      have w := rest _ v.order (fun y m => small y (List.mem_cons_of_mem _ m))
      refine ⟨w.order, v.old.trans w.old, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | m
        · exact w.old (v.found List.mem_cons_self)
        · exact w.found m
      · intro y hy
        exact (w.low y hy).elim (v.low y) Or.inr

theorem topological (g : V → List V) (rank : V → Nat)
    (dec : ∀ x, ∀ y ∈ g x, rank y < rank x)
    (f : Nat) (starts : List V) (all : ∀ x, x ∈ starts)
    (small : ∀ x, rank x < f) :
    let out := traverse g f starts []
    out.Nodup ∧ (∀ x, x ∈ out) ∧ (∀ x, ∀ y ∈ g x, out.idxOf x < out.idxOf y) := by
  have v := traverse_spec g rank dec f f starts [] .nil (Nat.le_refl _) (fun x _ => small x)
  exact ⟨v.order.nodup, fun x => v.found (all x),
    fun x _ e => (v.order.before (v.found (all x)) e).2⟩

/-- §9.5. Breadth-first expansion on possibly infinite, finitely branching
graphs. A ball stores all vertices reached by the end of a layer. -/
def ball (g : V → List V) (s : V) : Nat → List V
  | 0 => [s]
  | d+1 =>
    let xs := ball g s d
    (xs ++ xs.flatMap g).dedup

inductive Walk (g : V → List V) (s : V) : V → Nat → Prop where
  | start : Walk g s s 0
  | step {x y d} : Walk g s x d → y ∈ g x → Walk g s y (d+1)

theorem ball_spec (g : V → List V) (s x : V) (d : Nat) :
    x ∈ ball g s d ↔ ∃ k ≤ d, Walk g s x k := by
  induction d generalizing x with
  | zero =>
    refine ⟨fun h => ?_, ?_⟩
    · simp [ball] at h
      subst x
      exact ⟨0, Nat.le_refl _, .start⟩
    · rintro ⟨k,h,w⟩
      cases w with
      | start => simp [ball]
      | step => omega
  | succ d ih =>
    simp only [ball, List.mem_dedup, List.mem_append, List.mem_flatMap]
    constructor
    · rintro (m | ⟨y,m,e⟩)
      · obtain ⟨k,h,w⟩ := (ih _).mp m
        exact ⟨k,by omega,w⟩
      · obtain ⟨k,h,w⟩ := (ih _).mp m
        exact ⟨k+1,by omega,.step w e⟩
    · rintro ⟨k,h,w⟩
      cases w with
      | start => exact .inl ((ih _).mpr ⟨0,Nat.zero_le _,.start⟩)
      | @step y z a v e => exact .inr ⟨y, (ih _).mpr ⟨a,by omega,v⟩,e⟩

theorem shortest (g : V → List V) (s x : V) (d : Nat)
    (old : x ∉ ball g s d) (new : x ∈ ball g s (d+1)) :
    Walk g s x (d+1) ∧ ∀ k, Walk g s x k → d+1 ≤ k := by
  have lb : ∀ k, Walk g s x k → d+1 ≤ k := by
    intro k h
    exact Nat.lt_of_not_ge (fun le => old ((ball_spec g s x d).mpr ⟨k,le,h⟩))
  obtain ⟨k,le,w⟩ := (ball_spec g s x _).mp new
  exact ⟨Nat.le_antisymm le (lb k w) ▸ w, lb⟩

/-- Figure 9.11. Multiplication by two and truncated division by three. -/
def moves (n : Nat) : List Nat := if n < 3 then [2*n] else [2*n,n/3]

theorem thirteen : Walk moves 1 13 9 ∧ ∀ k, Walk moves 1 13 k → 9 ≤ k :=
  shortest moves 1 13 8 (by decide) (by decide)

end Brassard.ExploringGraphs.Directed
