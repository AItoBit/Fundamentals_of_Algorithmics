import Std

/-! # §5.7 • Binary heaps and heapsort

Keys are naturals, including zero. The same downwards repair handles a new
key and a vacant root. A vacancy sinks to a leaf, so deletion leaves holes
in the original shape. This tree variant needs no last-slot lookup.
The model charges one step per level visited, including the final level. -/

namespace Brassard.DataStructures.BinaryHeap

inductive Tree where
  | empty
  | node (key : Nat) (left right : Tree)
  deriving Repr, DecidableEq

open Tree

def vals : Tree → List Nat
  | empty => []
  | node x l r => x :: (vals l ++ vals r)

def top : Tree → Nat
  | empty => 0
  | node x _ _ => x + 1

def root : Tree → Nat
  | empty => 0
  | node x _ _ => x

def rest : Tree → List Nat
  | empty => []
  | node _ l r => vals l ++ vals r

def height : Tree → Nat
  | empty => 0
  | node _ l r => max (height l) (height r) + 1

def Heap : Tree → Prop
  | empty => True
  | node x l r => Heap l ∧ Heap r ∧ (∀ y ∈ vals l ++ vals r, y ≤ x)

theorem root_max {t : Tree} (h : Heap t) {y} (hy : y ∈ vals t) : y < top t := by
  cases t with
  | empty => simp [vals] at hy
  | node x l r =>
    simp only [Heap] at h
    simp only [vals, List.mem_cons] at hy
    simp only [top]
    rcases hy with rfl | hy
    · omega
    · exact Nat.lt_succ_of_le (h.2.2 _ hy)

theorem fields {t : Tree} (h : 0 < top t) :
    top t = root t + 1 ∧ vals t = root t :: rest t := by
  cases t <;> simp_all [top, vals, root, rest]

def score : Option Nat → Nat
  | none => 0
  | some x => x+1

/-- Sift down a replacement value, or promote the larger child into a vacancy. -/
def repair (x : Option Nat) : Tree → Tree
  | empty => empty
  | node _ l r =>
    if score x < top l ∧ top r ≤ top l then node (root l) (repair x l) r
    else if score x < top r then node (root r) l (repair x r)
    else match x with
      | none => empty
      | some y => node y l r

def Children : Tree → Prop
  | empty => True
  | node _ l r => Heap l ∧ Heap r

theorem Heap.children {t} (h : Heap t) : Children t := by
  cases t <;> simp_all [Heap, Children]

theorem smaller {x : Option Nat} {t : Tree} (ht : Heap t) (hx : score x < top t)
    {y} (hy : y ∈ x.toList ++ rest t) : y ≤ root t := by
  obtain ⟨e, p⟩ := fields (show 0 < top t by omega)
  rcases List.mem_append.mp hy with hy | hy
  · cases x <;> simp_all [score] <;> omega
  · have := root_max ht (show y ∈ vals t from p.symm ▸ List.mem_cons_of_mem _ hy)
    omega

theorem repair_spec (t : Tree) (x : Option Nat) (hc : Children t) (hn : 0 < top t) :
    Heap (repair x t) ∧ (vals (repair x t)).Perm (x.toList ++ rest t) ∧
    height (repair x t) ≤ height t := by
  induction t with
  | empty => simp [top] at hn
  | node z l r il ir =>
    obtain ⟨hl, hr⟩ := (show Heap l ∧ Heap r from hc)
    simp only [repair, rest, height]
    split
    next h =>
      have hp : 0 < top l := by omega
      obtain ⟨he, hv⟩ := fields hp
      obtain ⟨ho, pm, hs⟩ := il hl.children hp
      refine ⟨⟨ho, hr, ?_⟩, ?_, ?_⟩
      · intro y hy
        rcases List.mem_append.mp hy with hy | hy
        · exact smaller hl h.1 (pm.mem_iff.mp hy)
        · have := root_max hr hy
          omega
      · rw [vals, hv, ← List.append_assoc x.toList (root l :: rest l)]
        exact ((pm.append_right (vals r)).cons (root l)).trans
          ((List.perm_middle (a := root l) (l₁ := x.toList) (l₂ := rest l)).symm.append_right (vals r))
      · simp only [height]
        omega
    next h =>
      split
      next h' =>
        have hp : 0 < top r := by omega
        obtain ⟨he, hv⟩ := fields hp
        obtain ⟨ho, pm, hs⟩ := ir hr.children hp
        refine ⟨⟨hl, ho, ?_⟩, ?_, ?_⟩
        · intro y hy
          rcases List.mem_append.mp hy with hy | hy
          · have := root_max hl hy
            omega
          · exact smaller hr h' (pm.mem_iff.mp hy)
        · rw [vals, hv]
          refine ((pm.append_left (vals l)).cons (root r)).trans ?_
          cases x with
          | none => exact List.perm_middle.symm
          | some x =>
            simp only [Option.toList, List.singleton_append]
            exact (List.perm_middle.cons (root r)).trans
              ((List.Perm.swap _ _ _).trans (List.perm_middle.symm.cons x))
        · simp only [height]
          omega
      next h' =>
        cases x with
        | some x =>
          refine ⟨⟨hl, hr, ?_⟩, List.Perm.refl _, Nat.le_refl _⟩
          intro y hy
          simp only [score] at h h'
          rcases List.mem_append.mp hy with hy | hy
          · have := root_max hl hy
            omega
          · have := root_max hr hy
            omega
        | none =>
          cases l <;> cases r <;> simp_all [top, score, Heap, vals, height]

def makeHeap : Tree → Tree
  | empty => empty
  | node x l r => repair (some x) (node x (makeHeap l) (makeHeap r))

theorem makeHeap_spec (t : Tree) :
    Heap (makeHeap t) ∧ (vals (makeHeap t)).Perm (vals t) ∧ height (makeHeap t) ≤ height t := by
  induction t with
  | empty => exact ⟨trivial, List.Perm.refl _, Nat.le_refl _⟩
  | node x l r il ir =>
    obtain ⟨h, p, a⟩ := repair_spec (node x (makeHeap l) (makeHeap r))
      (some x) ⟨il.1, ir.1⟩ (Nat.succ_pos x)
    refine ⟨h, p.trans ((il.2.1.append ir.2.1).cons x), Nat.le_trans a ?_⟩
    simp only [height]
    have := il.2.2
    have := ir.2.2
    omega

def drain : Nat → Tree → List Nat
  | 0, _ => []
  | _+1, empty => []
  | n+1, node x l r => x :: drain n (repair none (node x l r))

theorem drain_spec (n : Nat) (t : Tree) (h : Heap t) (hn : (vals t).length ≤ n) :
    (drain n t).Perm (vals t) ∧ (drain n t).Pairwise (· ≥ ·) := by
  induction n generalizing t with
  | zero => cases t <;> simp_all [vals, drain]
  | succ n ih =>
    cases t with
    | empty => simp [drain, vals]
    | node x l r =>
      obtain ⟨ho, pm, _⟩ := repair_spec (node x l r) none h.children (Nat.succ_pos x)
      simp only [vals, List.length_cons] at hn
      obtain ⟨p, s⟩ := ih _ ho (pm.length_eq ▸ Nat.le_of_succ_le_succ hn)
      have q : (drain n (repair none (node x l r))).Perm (vals l ++ vals r) := p.trans pm
      rw [drain, List.pairwise_cons]
      exact ⟨q.cons x, fun y hy => h.2.2 y (q.mem_iff.mp hy), s⟩

def heapSort (t : Tree) := drain (vals t).length (makeHeap t)

theorem heapSort_correct (t : Tree) :
    (heapSort t).Perm (vals t) ∧ (heapSort t).Pairwise (· ≥ ·) := by
  obtain ⟨h,p,_⟩ := makeHeap_spec t
  obtain ⟨q,s⟩ := drain_spec (vals t).length _ h (Nat.le_of_eq p.length_eq)
  exact ⟨q.trans p, s⟩

/-- Every essentially complete heap is locally balanced. -/
def Balanced : Tree → Prop
  | empty => True
  | node _ l r => Balanced l ∧ Balanced r ∧
      height l ≤ height r + 1 ∧ height r ≤ height l + 1

def buildBudget : Tree → Nat
  | empty => 0
  | node x l r => buildBudget l + buildBudget r + height (node x l r)

/-- Theorem 5.7.1. Sum of the maximal descent lengths for bottom-up construction. -/
theorem linear_build (t : Tree) (hb : Balanced t) :
    buildBudget t + height t ≤ 3 * (vals t).length := by
  induction t with
  | empty => simp [buildBudget, height]
  | node x l r il ir =>
    specialize il hb.1
    specialize ir hb.2.1
    have := hb.2.2
    simp only [buildBudget, height, vals, List.length_cons, List.length_append]
    omega

def drainBudget : Nat → Tree → Nat
  | 0, _ => 0
  | _+1, empty => 0
  | n+1, node x l r => height (node x l r) + drainBudget n (repair none (node x l r))

theorem drain_bound (n : Nat) (t : Tree) (h : Heap t) :
    drainBudget n t ≤ n * height t := by
  induction n generalizing t with
  | zero => simp [drainBudget]
  | succ n ih =>
    cases t with
    | empty => simp [drainBudget]
    | node x l r =>
      obtain ⟨ho, _, he⟩ := repair_spec (node x l r) none h.children (Nat.succ_pos x)
      rw [drainBudget, Nat.succ_mul, Nat.add_comm]
      exact Nat.add_le_add_right (Nat.le_trans (ih _ ho) (Nat.mul_le_mul_left n he)) _

/-- Theorem 5.7.2. The complete input has at least 2^(height−1) nodes
when nonempty. The model counts all successive paths, even after holes appear. -/
theorem heapSort_bound (t : Tree) (hb : Balanced t)
    (hc : height t ≤ (vals t).length.log2 + 1) :
    buildBudget t + drainBudget (vals t).length (makeHeap t) ≤
      (vals t).length * ((vals t).length.log2 + 4) := by
  obtain ⟨h,_,hs⟩ := makeHeap_spec t
  have d := Nat.le_trans (drain_bound (vals t).length _ h) (Nat.mul_le_mul_left _ (Nat.le_trans hs hc))
  have b := linear_build t hb
  rw [Nat.mul_add] at d ⊢
  omega

/-- Count actual calls on a nonempty node, following the same child as repair. -/
def visits (x : Option Nat) : Tree → Nat
  | empty => 0
  | node _ l r => 1 +
    if score x < top l ∧ top r ≤ top l then visits x l
    else if score x < top r then visits x r else 0

theorem visits_le (x : Option Nat) (t : Tree) : visits x t ≤ height t := by
  induction t with
  | empty => simp [visits, height]
  | node z l r il ir =>
    rw [visits, height]
    split
    · omega
    · split <;> omega

def buildWork : Tree → Nat
  | empty => 0
  | node x l r => buildWork l + buildWork r +
      visits (some x) (node x (makeHeap l) (makeHeap r))

theorem buildWork_le (t : Tree) : buildWork t ≤ buildBudget t := by
  induction t with
  | empty => exact Nat.le_refl _
  | node x l r il ir =>
    rw [buildWork, buildBudget]
    refine Nat.add_le_add (Nat.add_le_add il ir) (Nat.le_trans (visits_le _ _) ?_)
    have := (makeHeap_spec l).2.2
    have := (makeHeap_spec r).2.2
    simp only [height]
    omega

/-- All levels are filled. The index counts levels, starting at zero for ∅. -/
inductive Full : Tree → Nat → Prop
  | empty : Full Tree.empty 0
  | node {l r h} (x) : Full l h → Full r h → Full (Tree.node x l r) (h+1)

/-- The last level is a nonempty left-justified prefix, except in an empty tree. -/
inductive Complete : Tree → Nat → Prop
  | empty : Complete Tree.empty 0
  | leaf (x) : Complete (Tree.node x Tree.empty Tree.empty) 1
  | left {l r h} (x) : Complete l (h+1) → Full r h → Complete (Tree.node x l r) (h+2)
  | right {l r h} (x) : Full l (h+1) → Complete r (h+1) → Complete (Tree.node x l r) (h+2)

theorem Full.stats {t h} (p : Full t h) :
    Balanced t ∧ height t = h ∧ (vals t).length + 1 = 2^h := by
  induction p with
  | empty => simp [Balanced, height, vals]
  | node x _ _ il ir =>
    simp only [Balanced, height, vals, List.length_cons, List.length_append, Nat.pow_succ]
    exact ⟨⟨il.1, ir.1, by omega, by omega⟩, by omega, by omega⟩

theorem Complete.stats {t h} (p : Complete t h) :
    Balanced t ∧ height t = h ∧ 2^h ≤ 2 * (vals t).length + (if h = 0 then 1 else 0) := by
  induction p with
  | empty => simp [Balanced, height, vals]
  | leaf => simp [Balanced, height, vals]
  | @left l r h x _ hr il =>
    have ir := hr.stats
    simp only [Balanced, height, vals, List.length_cons, List.length_append,
      Nat.pow_succ, Nat.succ_ne_zero, if_false] at il ⊢
    exact ⟨⟨il.1, ir.1, by omega, by omega⟩, by omega, by omega⟩
  | @right l r h x hl _ ir =>
    have il := hl.stats
    simp only [Balanced, height, vals, List.length_cons, List.length_append,
      Nat.pow_succ, Nat.succ_ne_zero, if_false] at ir il ⊢
    exact ⟨⟨il.1, ir.1, by omega, by omega⟩, by omega, by omega⟩

/-- Both time bounds now follow from shape alone. -/
theorem complete_costs {t h} (p : Complete t h) :
    buildWork t ≤ 3 * (vals t).length ∧
    buildWork t + drainBudget (vals t).length (makeHeap t) ≤
      (vals t).length * ((vals t).length.log2 + 4) := by
  obtain ⟨hb,hh,hp⟩ := p.stats
  have hw := buildWork_le t
  have := linear_build t hb
  refine ⟨by omega, Nat.le_trans (Nat.add_le_add_right hw _) (heapSort_bound _ hb ?_)⟩
  cases h with
  | zero => omega
  | succ h =>
    simp only [Nat.succ_ne_zero, if_false, Nat.pow_succ] at hp
    have pos : 0 < 2 ^ h := Nat.pow_pos (by decide)
    have hlog := (Nat.le_log2 (n := (vals t).length) (k := h) (by omega)).2 (by omega)
    omega

example : heapSort (node 3 (node 7 empty empty) (node 3 empty empty)) = [7,3,3] := by decide

end Brassard.DataStructures.BinaryHeap
