import Std

/-! # §§5.1–5.6 • Elementary representations and their observable operations -/

namespace Brassard.DataStructures

variable {α β : Type}

namespace ArrayModel

/-- §5.1. The byte address of an element indexed from one. -/
theorem address (k : Nat) (h : 1 ≤ k) : 5000 + 4*(k-1) = 4996 + 4*k := by omega

def push (capacity : Nat) (x : α) (s : List α) :=
  if s.length < capacity then some (x :: s) else none

def pop : List α → Option (α × List α)
  | [] => none
  | x :: xs => some (x,xs)

theorem lifo {cap : Nat} {s : List α} (x : α) (h : s.length < cap) :
    (push cap x s).bind pop = some (x,s) := by simp [push,h,pop]

theorem overflow {cap : Nat} {s : List α} (x : α) (h : cap ≤ s.length) :
    push cap x s = none := by simp [push, Nat.not_lt_of_le h]

/-- A queue with its rear segment stored in reverse order. -/
structure Queue (α : Type) where
  front : List α
  rear : List α

def Queue.items (q : Queue α) := q.front ++ q.rear.reverse
def enqueue (x : α) (q : Queue α) : Queue α := { q with rear := x :: q.rear }

def dequeue : Queue α → Option (α × Queue α)
  | ⟨x :: xs, ys⟩ => some (x,⟨xs,ys⟩)
  | ⟨[], ys⟩ => (pop ys.reverse).map fun z => (z.1, ⟨z.2,[]⟩)

theorem enqueue_spec (x : α) (q : Queue α) :
    (enqueue x q).items = q.items ++ [x] := by simp [enqueue,Queue.items]

theorem dequeue_spec (q : Queue α) :
    (dequeue q).map (fun z => (z.1,z.2.items)) = pop q.items := by
  obtain ⟨xs,ys⟩ := q
  cases xs with
  | nil =>
    simp only [dequeue, Queue.items, List.nil_append]
    cases ys.reverse <;> simp [pop]
  | cons => rfl

/-- Virtual initialization (Problems 5.3–5.5). The data index may be any
decidable key type including pairs. Slots are numbered from zero. -/
structure Virtual (α β : Type) where
  count : Nat
  slot : α → Nat
  owner : Nat → α
  data : α → β

variable [DecidableEq α]

def reset (a : Virtual α β) := { a with count := 0 }

def read (a : Virtual α β) (i : α) :=
  if a.slot i < a.count ∧ a.owner (a.slot i) = i then some (a.data i) else none

def store (a : Virtual α β) (i : α) (v : β) : Virtual α β :=
  let d := fun j => if j = i then v else a.data j
  if a.slot i < a.count ∧ a.owner (a.slot i) = i then { a with data := d }
  else
    ⟨a.count + 1, fun j => if j = i then a.count else a.slot j,
      fun k => if k = a.count then i else a.owner k, d⟩

theorem read_reset (a : Virtual α β) (i : α) : read (reset a) i = none := by
  simp [read, reset]

theorem read_store (a : Virtual α β) (i j : α) (v : β) :
    read (store a i v) j = if j = i then some v else read a j := by
  unfold store
  simp only
  split
  next h =>
    by_cases e : j = i
    · subst j
      simp [read, h]
    · simp [read,e]
  next =>
    by_cases e : j = i
    · subst j
      simp [read]
    · by_cases s : a.slot j = a.count
      · simp [read,e,s,Ne.symm e]
      · have : a.slot j < a.count+1 ↔ a.slot j < a.count := by omega
        simp [read,e,s,this]

end ArrayModel

namespace Linked

/-- §§5.2–5.3. None is the nil pointer. A cell contains data and a successor. -/
structure Cell (α : Type) where
  value : α
  next : Option Nat

abbrev Memory (α : Type) := Nat → Cell α

inductive Chain (m : Memory α) : Option Nat → List α → Prop
  | nil : Chain m none []
  | cons {i xs} : Chain m (m i).next xs → Chain m (some i) ((m i).value :: xs)

def access (m : Memory α) : Option Nat → Nat → Option α
  | none, _ => none
  | some i, 0 => some (m i).value
  | some i, k+1 => access m (m i).next k

theorem access_spec {m : Memory α} {i xs} (h : Chain m i xs) (k : Nat) :
    access m i k = xs[k]? := by
  induction h generalizing k with
  | nil => simp [access]
  | cons h ih => cases k <;> simp [access,ih]

end Linked

namespace Graph

/-- §5.4. Conversion from an adjacency list to a Boolean matrix. -/
def matrix [DecidableEq α] (g : α → List α) (u v : α) : Bool := decide (v ∈ g u)

def neighbours (vertices : List α) (m : α → α → Bool) (x : α) :=
  vertices.filter (m x)

theorem round_trip [DecidableEq α] (g : α → List α) (vs : List α) (x y : α) (hy : y ∈ vs) :
    y ∈ neighbours vs (matrix g) x ↔ y ∈ g x := by simp [neighbours,matrix,hy]

theorem symmetric [DecidableEq α] (g : α → List α) :
    (∀ x y, y ∈ g x ↔ x ∈ g y) ↔ (∀ x y, matrix g x y = matrix g y x) := by
  simp [matrix]

/-- Figure 5.3, using the numbers 0,1,2,3 for the four Greek labels. -/
def fig53 : Nat → List Nat
  | 0 => [1,2]
  | 1 => [3]
  | 2 => [0,1,3]
  | _ => []

example : neighbours [0,1,2,3] (matrix fig53) 2 = [0,1,3] := by decide

end Graph

namespace SearchTree

/-- §5.5. The non-strict inequalities allow repeated keys on either side. -/
inductive Tree where
  | nil
  | node (value : Nat) (l r : Tree)

open Tree

def keys : Tree → List Nat
  | nil => []
  | node x l r => x :: (keys l ++ keys r)

def Ordered : Tree → Prop
  | nil => True
  | node x l r => Ordered l ∧ Ordered r ∧ (∀ y ∈ keys l, y ≤ x) ∧ (∀ y ∈ keys r, x ≤ y)

def search (x : Nat) : Tree → Option Tree
  | nil => none
  | node y l r =>
    if x = y then some (node y l r) else if x < y then search x l else search x r

theorem search_correct (x : Nat) (t : Tree) (h : Ordered t) :
    (search x t).isSome = true ↔ x ∈ keys t := by
  induction t with
  | nil => simp [search,keys]
  | node y l r il ir =>
    rw [search,keys,List.mem_cons,List.mem_append]
    split
    next e => simp [e]
    next e =>
      split
      next s =>
        have nr : x ∉ keys r := fun m => (Nat.not_le_of_lt s) (h.2.2.2 _ m)
        simp [il h.1,e,nr]
      next s =>
        have nl : x ∉ keys l := fun m => e (Nat.le_antisymm (h.2.2.1 _ m) (Nat.le_of_not_lt s))
        simp [ir h.2.1,e,nl]

def levels : Tree → Nat
  | nil => 0
  | node _ l r => 1 + max (levels l) (levels r)

def probes (x : Nat) : Tree → Nat
  | nil => 0
  | node y l r => 1 + if x = y then 0 else if x < y then probes x l else probes x r

theorem probes_bound (x : Nat) (t : Tree) : probes x t ≤ levels t := by
  induction t with
  | nil => exact Nat.le_refl _
  | node y l r il ir =>
    rw [probes,levels]
    split
    · omega
    · split <;> omega

end SearchTree

namespace Table

/-- §5.6. Associate each hash value with a chain. A new binding shadows
older bindings for the same key. Other keys survive collisions. -/
abbrev Buckets (α β : Type) := Nat → List (α × β)

variable [DecidableEq α]

def lookup (x : α) : List (α × β) → Option β
  | [] => none
  | (y,v) :: xs => if x = y then some v else lookup x xs

def get (h : α → Nat) (a : Buckets α β) (x : α) := lookup x (a (h x))

def put (h : α → Nat) (a : Buckets α β) (x : α) (v : β) : Buckets α β :=
  fun i => if i = h x then (x,v) :: a i else a i

theorem get_put (h : α → Nat) (a : Buckets α β) (x y : α) (v : β) :
    get h (put h a x v) y = if y = x then some v else get h a y := by
  by_cases e : y = x
  · subst y
    simp [get,put,lookup]
  · by_cases c : h y = h x <;> simp [get,put,lookup,c,e]

end Table

end Brassard.DataStructures
