import Std

/-! # §9.3.1 • Articulation points

The input consists of the child lists, upward non-tree edges, and preorder
numbers of an undirected DFS tree. The postorder recurrence is proved against
its path semantics. The cut test uses explicit structural hypotheses on this
tree. No correspondence with a particular DFS implementation is assumed
silently. -/

namespace Brassard.ExploringGraphs.LowLinks

variable {V : Type}

structure Tree (V : Type) where
  child : V → List V
  back : V → List V
  num : V → Nat

inductive Below (t : Tree V) : V → V → Prop where
  | here {x} : Below t x x
  | down {x y z} : y ∈ t.child x → Below t y z → Below t x z

def minimum (b : Nat) : List Nat → Nat
  | [] => b
  | x :: xs => min x (minimum b xs)

theorem minimum_lt (b k : Nat) (xs : List Nat) :
    minimum b xs < k ↔ b < k ∨ ∃ u ∈ xs, u < k := by
  induction xs with
  | nil => simp [minimum]
  | cons x xs ih =>
    rw [minimum]
    have h : min x (minimum b xs) < k ↔ x < k ∨ minimum b xs < k := by omega
    rw [h,ih]
    simp [or_left_comm]

/-- At each vertex use the minimum of its preorder number, all upward
neighbours' numbers and all children's computed results. -/
def highest (t : Tree V) : Nat → V → Nat
  | 0, x => t.num x
  | n+1, x =>
    minimum (t.num x) ((t.back x).map t.num ++ (t.child x).map (highest t n))

def ReachesBefore (t : Tree V) (x : V) (k : Nat) :=
  ∃ z, Below t x z ∧ (t.num z < k ∨ ∃ y ∈ t.back z, t.num y < k)

theorem highest_spec (t : Tree V) (height : V → Nat)
    (dec : ∀ x, ∀ y ∈ t.child x, height y < height x)
    (f : Nat) (x : V) (enough : height x < f) (k : Nat) :
    highest t f x < k ↔ ReachesBefore t x k := by
  induction f generalizing x with
  | zero => omega
  | succ f ih =>
    rw [highest,minimum_lt]
    constructor
    · rintro (h | ⟨u,m,h⟩)
      · exact ⟨x,.here,.inl h⟩
      rcases List.mem_append.mp m with a | b
      · obtain ⟨y,e,rfl⟩ := List.mem_map.mp a
        exact ⟨x,.here,.inr ⟨y,e,h⟩⟩
      · obtain ⟨y,e,rfl⟩ := List.mem_map.mp b
        have := dec x y e
        obtain ⟨z,d,p⟩ := (ih y (by omega)).mp h
        exact ⟨z,.down e d,p⟩
    · rintro ⟨z,d,p⟩
      cases d with
      | here =>
        rcases p with h | ⟨y,m,h⟩
        · exact .inl h
        · exact .inr ⟨_,List.mem_append_left _ (List.mem_map.mpr ⟨y,m,rfl⟩),h⟩
      | @down _ y z e d =>
        have := dec x y e
        exact .inr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨y,e,rfl⟩),
          (ih y (by omega)).mpr ⟨z,d,p⟩⟩

/-- All vertices on a surviving path avoid the deleted vertex p. -/
inductive Path (E : V → V → Prop) (p a : V) : V → Prop where
  | start : a ≠ p → Path E p a a
  | step {x y} : Path E p a x → E x y → y ≠ p → Path E p a y

variable {E : V → V → Prop} {p a x y : V}

theorem Path.end_ne (h : Path E p a x) : x ≠ p := by
  cases h with
  | start e => exact e
  | step _ _ e => exact e

theorem Path.trans (h : Path E p a x) (g : Path E p x y) : Path E p a y := by
  induction g with
  | start => exact h
  | step _ e ne ih => exact .step ih e ne

theorem first_entry (region : V → Prop) (out : ¬ region a) (h : Path E p a x)
    (inside : region x) :
    ∃ u v, ¬ region u ∧ region v ∧ u ≠ p ∧ E u v := by
  induction h with
  | start => contradiction
  | @step u v h e _ ih =>
    by_cases b : region u
    · exact ih b
    · exact ⟨u,v,b,inside,h.end_ne,e⟩

/-- The expected decomposition at a non-root p. Take a to be its parent.
The upper component is internally connected, as are the child subtrees.
An entry from outside a child subtree avoiding p must be a non-tree edge
from a strict ancestor. These hypotheses separate the DFS tree properties
from the correctness of the subsequent numerical test. -/
structure Split (t : Tree V) (E : V → V → Prop) (p a : V) : Prop where
  earlier : t.num a < t.num p
  later : ∀ c ∈ t.child p, ∀ z, Below t c z → t.num p < t.num z
  trunk : ∀ z, z ≠ p → (∀ c ∈ t.child p, ¬ Below t c z) → Path E p a z
  branch : ∀ c ∈ t.child p, ∀ u v, Below t c u → Below t c v → Path E p u v
  edge : ∀ v, ∀ u ∈ t.back v, E u v
  crossing : ∀ c ∈ t.child p, ∀ u v, ¬ Below t c u → Below t c v →
    u ≠ p → E u v → u ∈ t.back v ∧ t.num u < t.num p

/-- An undirected surviving graph is connected precisely when the chosen
surviving anchor reaches every surviving vertex. -/
def ConnectedFrom (E : V → V → Prop) (p a : V) : Prop :=
  ∀ x, x ≠ p → Path E p a x

theorem nonroot_test (t : Tree V) (s : Split t E p a) (height : V → Nat)
    (dec : ∀ x, ∀ y ∈ t.child x, height y < height x) (f : Nat) (enough : height p ≤ f) :
    ConnectedFrom E p a ↔ ∀ c ∈ t.child p, highest t f c < t.num p := by
  have side : ∀ c ∈ t.child p, ∀ z, Below t c z → z ≠ p := by
    intro c hc z hz eq
    exact (Nat.ne_of_lt (s.later c hc z hz)) (congrArg t.num eq.symm)
  have spec : ∀ c ∈ t.child p, highest t f c < t.num p ↔ ReachesBefore t c (t.num p) :=
    fun c hc => highest_spec t height dec f c (Nat.lt_of_lt_of_le (dec p c hc) enough) _
  constructor
  · intro conn c hc
    apply (spec c hc).mpr
    have out : ¬ Below t c a := fun h =>
      Nat.lt_asymm s.earlier (s.later _ hc _ h)
    obtain ⟨u,v,hu,hv,ne,e⟩ := first_entry (Below t c) out
      (conn c (side c hc c .here)) .here
    exact ⟨v,hv,.inr ⟨u,s.crossing c hc u v hu hv ne e⟩⟩
  · intro ok z nz
    by_cases upper : ∀ c ∈ t.child p, ¬ Below t c z
    · exact s.trunk z nz upper
    classical
    have ex : ∃ c ∈ t.child p, Below t c z := by
      refine Classical.byContradiction (fun no => ?_)
      exact upper (fun c m d => no ⟨c,m,d⟩)
    obtain ⟨c,hc,d⟩ := ex
    obtain ⟨v,hv,h⟩ := (spec c hc).mp (ok c hc)
    rcases h with lt | ⟨u,m,lt⟩
    · exact False.elim (Nat.lt_asymm lt (s.later _ hc _ hv))
    · have ne : u ≠ p := fun e => (Nat.ne_of_lt lt) (congrArg t.num e)
      have trunk := s.trunk u ne (fun i hi l => Nat.lt_asymm lt (s.later i hi u l))
      exact (Path.step trunk (s.edge v u m) (side _ hc _ hv)).trans (s.branch c hc v z hv d)

theorem articulation_iff (t : Tree V) (s : Split t E p a) (height : V → Nat)
    (dec : ∀ x, ∀ y ∈ t.child x, height y < height x) (f : Nat) (enough : height p ≤ f) :
    ¬ ConnectedFrom E p a ↔ ∃ c ∈ t.child p, t.num p ≤ highest t f c := by
  rw [nonroot_test t s height dec f enough]
  constructor
  · intro h
    classical
    refine Classical.byContradiction (fun no => ?_)
    exact h (fun c m => Nat.lt_of_not_ge (fun le => no ⟨c,m,le⟩))
  · rintro ⟨c,m,le⟩ h
    exact (Nat.not_lt_of_ge le) (h c m)

/-- For the root, the child subtrees partition the surviving vertices, and
an edge between survivors cannot change branches. -/
structure RootSplit (t : Tree V) (E : V → V → Prop) (p : V) : Prop where
  cover : ∀ x, x ≠ p → ∃ c ∈ t.child p, Below t c x
  child_ne : ∀ c ∈ t.child p, c ≠ p
  separate : ∀ c ∈ t.child p, ∀ d ∈ t.child p, c ≠ d → ¬ Below t c d
  branch : ∀ c ∈ t.child p, ∀ u v, Below t c u → Below t c v → Path E p u v
  stays : ∀ c ∈ t.child p, ∀ u v, Below t c u → E u v → v ≠ p → Below t c v

def Disconnected (E : V → V → Prop) (p : V) :=
  ∃ x y, x ≠ p ∧ y ≠ p ∧ ¬ Path E p x y

theorem root_test (t : Tree V) (s : RootSplit t E p) :
    Disconnected E p ↔ ∃ c ∈ t.child p, ∃ d ∈ t.child p, c ≠ d := by
  constructor
  · rintro ⟨x,y,nx,ny,no⟩
    obtain ⟨c,hc,xc⟩ := s.cover x nx
    obtain ⟨d,hd,yd⟩ := s.cover y ny
    refine ⟨c,hc,d,hd,fun eq => ?_⟩
    subst d
    exact no (s.branch c hc x y xc yd)
  · rintro ⟨c,hc,d,hd,ne⟩
    refine ⟨c,d,s.child_ne c hc,s.child_ne d hd,fun path => ?_⟩
    apply s.separate c hc d hd ne
    clear hd ne
    induction path with
    | start => exact .here
    | step _ e nv ih => exact s.stays c hc _ _ ih e nv

end Brassard.ExploringGraphs.LowLinks
