import Std

/-! # §5.9 • Disjoint sets

A parent array is a function. A finite path certificate records the *exact*
number of edges to a fixed point, so all executable loops have explicit fuel.
A separate inductive history counts the members and ranks of merged sets. -/

namespace Brassard.DataStructures.UnionFind

abbrev Parent := Nat → Nat

inductive Walk (p : Parent) : Nat → Nat → Nat → Prop
  | stop {r} : p r = r → Walk p r r 0
  | step {x r n} : p x ≠ x → Walk p (p x) r n → Walk p x r (n+1)

variable {p : Parent} {x r s n m : Nat}

theorem Walk.fixed (w : Walk p x r n) : p r = r := by
  induction w with
  | stop h => exact h
  | step _ _ ih => exact ih

theorem Walk.unique (w : Walk p x r n) (v : Walk p x s m) : r = s ∧ n = m := by
  induction w generalizing m with
  | stop h =>
    cases v with
    | stop => exact ⟨rfl,rfl⟩
    | step e _ => contradiction
  | step e _ ih =>
    cases v with
    | stop => contradiction
    | step _ v => exact ⟨(ih v).1, congrArg Nat.succ (ih v).2⟩

def find2 (p : Parent) (x : Nat) : Nat → Nat
  | 0 => x
  | f+1 => if p x = x then x else find2 p (p x) f

theorem find2_correct (w : Walk p x r n) (f : Nat) (h : n ≤ f) : find2 p x f = r := by
  induction w generalizing f with
  | stop e => cases f <;> simp [find2, e]
  | step e _ ih =>
    cases f with
    | zero => omega
    | succ f => rw [find2, if_neg e, ih f (by omega)]

/-- Redirect a known root in a single array write. -/
def link (p : Parent) (r s : Nat) : Parent := fun i => if i = r then s else p i

theorem link_effect {a b : Nat} (w : Walk p x r n)
    (ha : p a = a) (hb : p b = b) (e : a ≠ b) :
    Walk (link p a b) x (if r = a then b else r) (if r = a then n+1 else n) := by
  induction w with
  | stop h =>
    split
    next eq =>
      subst a
      apply Walk.step
      · simp [link, Ne.symm e]
      · simp only [link, if_true]
        exact .stop (by simp [link, Ne.symm e, hb])
    next ne => exact .stop (by simp [link, ne, h])
  | @step y z k h _ ih =>
    have hy : y ≠ a := fun e => h (by rw [e, ha])
    have pe : link p a b y = p y := by simp [link, hy]
    split <;> rename_i eq <;> simp only [eq, if_true, if_false] at ih
    all_goals
      apply Walk.step
      · rwa [pe]
      · rwa [pe]

/-- First pass of find3, omitting the fixed point. -/
def path (p : Parent) (x : Nat) : Nat → List Nat
  | 0 => []
  | f+1 => if p x = x then [] else x :: path p (p x) f

theorem path_spec (w : Walk p x r n) (f : Nat) (h : n ≤ f) :
    (path p x f).length = n ∧
    ∀ y ∈ path p x f, y ≠ r ∧ ∃ k, Walk p y r k := by
  induction w generalizing f with
  | stop e => cases f <;> simp [path, e]
  | @step y z k e v ih =>
    cases f with
    | zero => omega
    | succ f =>
      obtain ⟨hl, hm⟩ := ih f (by omega)
      rw [path, if_neg e, List.length_cons, hl]
      refine ⟨rfl, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with eq | hi
      · subst i
        exact ⟨fun h => e (by rw [h, v.fixed]), k+1, .step e v⟩
      · exact hm i hi

def redirect (p : Parent) (xs : List Nat) (r : Nat) : Parent :=
  fun i => if i ∈ xs then r else p i

/-- All representatives are preserved, even for paths entering the compressed
chain from another branch. No depth increases. -/
theorem compress_spec {xs : List Nat} (good : ∀ i ∈ xs, i ≠ r ∧ ∃ k, Walk p i r k)
    (w : Walk p x s n) : ∃ k ≤ n, Walk (redirect p xs r) x s k := by
  have fixed : redirect p xs r s = s := by
    unfold redirect
    split
    next h =>
      obtain ⟨e, _, v⟩ := good _ h
      exact (v.unique (Walk.stop w.fixed)).1
    next => exact w.fixed
  induction w with
  | stop h => exact ⟨0, Nat.le_refl _, .stop fixed⟩
  | @step y z k h u ih =>
    by_cases hy : y ∈ xs
    · obtain ⟨e, _, v⟩ := good _ hy
      have eq := (v.unique (Walk.step h u)).1
      subst z
      refine ⟨1, by omega, .step (by simp [redirect, hy, Ne.symm e]) ?_⟩
      have eq : redirect p xs r y = r := by simp [redirect, hy]
      rw [eq]
      exact .stop fixed
    · obtain ⟨a, ha, wa⟩ := ih fixed
      refine ⟨a+1, by omega, .step (by simp [redirect, hy, h]) ?_⟩
      have eq : redirect p xs r y = p y := by simp [redirect, hy]
      rwa [eq]

def find3 (p : Parent) (x fuel : Nat) : Nat × Parent :=
  let r := find2 p x fuel
  (r, redirect p (path p x fuel) r)

theorem find3_correct {y : Nat} (w : Walk p x r n) (v : Walk p y s m) (f : Nat) (h : n ≤ f) :
    (find3 p x f).1 = r ∧ (find3 p x f).2 x = r ∧
    ∃ k ≤ m, Walk (find3 p x f).2 y s k := by
  simp only [find3, find2_correct w f h]
  refine ⟨trivial, ?_, compress_spec (path_spec w f h).2 v⟩
  cases w with
  | stop e => simp [redirect,e]
  | step e u =>
    cases f with
    | zero => omega
    | succ => simp [redirect, path, e]

def mergeRank (a b : Nat) := if a = b then a + 1 else max a b

def merge3 (p rank : Parent) (a b : Nat) : Parent × Parent :=
  let winner := if rank a < rank b then b else a
  let loser := if rank a < rank b then a else b
  (link p loser winner, fun i => if i = winner then mergeRank (rank a) (rank b) else rank i)

theorem merge3_correct {a b : Nat} (rank : Parent) (ha : p a = a) (hb : p b = b)
    (e : a ≠ b) (w : Walk p x r n) :
    let winner := if rank a < rank b then b else a
    let loser := if rank a < rank b then a else b
    (merge3 p rank a b).2 winner = mergeRank (rank a) (rank b) ∧
    Walk (merge3 p rank a b).1 x (if r = loser then winner else r)
      (if r = loser then n+1 else n) := by
  by_cases h : rank a < rank b
  · simpa [merge3, h] using link_effect w ha hb e
  · simpa [merge3, h] using link_effect w hb ha (Ne.symm e)

/-- Only the losing tree gains a level. -/
theorem merged_height (a b : Nat) :
    mergeRank a b = if a < b then max (a+1) b else max a (b+1) := by
  unfold mergeRank
  split <;> split <;> omega

/-- The history records the size and rank of one component. Disjoint merge
adds cardinalities. Compression preserves cardinality and the stored rank. -/
inductive Built : Nat → Nat → Prop
  | singleton : Built 1 0
  | merge {a b i j} : Built a i → Built b j → Built (a+b) (mergeRank i j)

theorem power_bound (w : Built n r) : 2^r ≤ n := by
  induction w with
  | singleton => exact Nat.le_refl _
  | @merge a b i j _ _ l h =>
    unfold mergeRank
    split
    next e => subst j; rw [Nat.pow_succ]; omega
    next =>
      rcases Nat.le_total i j with u | u
      · rw [Nat.max_eq_right u]
        omega
      · rw [Nat.max_eq_left u]
        omega

/-- Theorem 5.9.1. Without compression rank is height. With compression it
remains an upper bound because all the original paths can only shorten. -/
theorem rank_log (w : Built n r) : r ≤ Nat.log2 n := by
  have h := power_bound w
  have := Nat.two_pow_pos r
  exact (Nat.le_log2 (by omega)).2 h

theorem logarithmic_find (w : Built n s) (v : Walk p x r m) (bound : m ≤ s) :
    find2 p x n.log2 = r := find2_correct v _ (Nat.le_trans bound (rank_log w))

/-- The chapter's Ackermann variant, extended by A(i,0)=0. -/
def ack : Nat → Nat → Nat
  | 0, j => 2*j
  | _+1, 0 => 0
  | _+1, 1 => 2
  | i+1, j+2 => ack i (ack (i+1) (j+1))

theorem ack_one (i : Nat) : ack i 1 = 2 := by cases i <;> rw [ack]

theorem ack_two (i : Nat) : ack i 2 = 4 := by
  induction i with
  | zero => rw [ack]
  | succ i ih => rw [ack, ack_one, ih]

theorem ack_pow (j : Nat) : ack 1 (j+1) = 2^(j+1) := by
  induction j with
  | zero => rw [ack_one]
  | succ j ih => rw [ack, ack, ih, Nat.pow_succ _ (j+1), Nat.mul_comm]

theorem ack_2_3 : ack 2 3 = 16 := by rw [ack, ack_two, ack_pow]
example : ack 3 3 = 65536 := by rw [ack, ack_two, ack, ack_2_3, ack_pow]

end Brassard.DataStructures.UnionFind
