import Std

/-! # §9.2 • Six traversals and preprocessing for ancestor queries -/

namespace Brassard.ExploringGraphs.Trees

variable {α : Type}

inductive Tree (α : Type) where
  | empty
  | node (value : α) (left right : Tree α)

open Tree

def size : Tree α → Nat
  | empty => 0
  | node _ l r => size l + size r + 1

def keys : Tree α → List α
  | empty => []
  | node x l r => x :: (keys l ++ keys r)

inductive Order where
  | pre
  | mid
  | post

/-- Arrange two recursive calls and one constant-time output action. -/
def combine (o : Order) (x : α) (a b : List α → List α) (tail : List α) :=
  match o with
  | .pre => x :: a (b tail)
  | .mid => a (x :: b tail)
  | .post => a (b (x :: tail))

def emit (o : Order) (rightFirst : Bool) : Tree α → List α → List α
  | empty, tail => tail
  | node x l r, tail =>
    let a := emit o rightFirst l
    let b := emit o rightFirst r
    if rightFirst then combine o x b a tail else combine o x a b tail

theorem combine_perm (o : Order) (x : α) (a b : List α → List α)
    (u v tail : List α) (ha : ∀ t, (a t).Perm (u ++ t))
    (hb : ∀ t, (b t).Perm (v ++ t)) :
    (combine o x a b tail).Perm (x :: (u ++ v ++ tail)) := by
  cases o with
  | pre =>
    rw [combine, List.append_assoc]
    exact ((ha _).trans ((hb _).append_left _)).cons _
  | mid =>
    rw [combine,List.append_assoc]
    exact (ha _).trans ((((hb _).cons x).append_left u).trans List.perm_middle)
  | post =>
    rw [combine]
    have p := (ha (b (x :: tail))).trans ((hb _).append_left u)
    rw [← List.append_assoc] at p
    exact p.trans List.perm_middle

theorem emit_perm (o : Order) (rightFirst : Bool) (t : Tree α) (tail : List α) :
    (emit o rightFirst t tail).Perm (keys t ++ tail) := by
  induction t generalizing tail with
  | empty => exact .refl _
  | node x l r il ir =>
    rw [emit,keys,List.cons_append]
    cases rightFirst with
    | false => exact combine_perm o x _ _ _ _ _ il ir
    | true =>
      exact (combine_perm o x _ _ _ _ _ ir il).trans
        ((List.perm_append_comm.append_right tail).cons x)

def calls : Tree α → Nat
  | empty => 1
  | node _ l r => calls l + calls r + 1

/-- Lemma 9.2.1. Exactly n output actions and 2n+1 recursive calls,
including calls on empty children. This gives both linear bounds. -/
theorem traversal_cost (o : Order) (rightFirst : Bool) (t : Tree α) :
    (emit o rightFirst t []).length = size t ∧ calls t = 2*size t + 1 := by
  rw [(emit_perm _ _ _ _).length_eq, List.append_nil]
  induction t with
  | empty => exact ⟨rfl,rfl⟩
  | node x l r il ir =>
    simp only [keys, List.length_cons,List.length_append,size,calls]
    omega

/-- §9.2.1. Exact break-even test with integer costs. -/
theorem worth_precomputing (setup direct fast n : Nat) (h : fast < direct) :
    setup + n*fast < n*direct ↔ setup / (direct-fast) < n := by
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_sub]
  omega

/-- Paths distinguish nodes even when their labels coincide. False goes left. -/
def Present : Tree α → List Bool → Prop
  | empty, _ => False
  | node _ _ _, [] => True
  | node _ l _, false :: p => Present l p
  | node _ _ r, true :: p => Present r p

def pre : Tree α → List Bool → Nat
  | empty, _ => 0
  | node _ _ _, [] => 1
  | node _ l _, false :: p => 1 + pre l p
  | node _ l r, true :: p => 1 + size l + pre r p

def post : Tree α → List Bool → Nat
  | empty, _ => 0
  | node _ l r, [] => size l + size r + 1
  | node _ l _, false :: p => post l p
  | node _ l r, true :: p => size l + post r p

theorem range {t : Tree α} {p : List Bool} (h : Present t p) :
    1 ≤ pre t p ∧ pre t p ≤ size t ∧ 1 ≤ post t p ∧ post t p ≤ size t := by
  induction t generalizing p with
  | empty => contradiction
  | node x l r il ir =>
    cases p with
    | nil => simp [pre,post,size]
    | cons d p =>
      cases d with
      | false =>
        specialize il h
        rw [pre,post,size]
        omega
      | true =>
        specialize ir h
        rw [pre,post,size]
        omega

/-- Inclusive comparisons implement the convention that a node is its own
ancestor. Strict comparisons are needed only for proper ancestry. -/
theorem ancestor {t : Tree α} {p q : List Bool} (hp : Present t p) (hq : Present t q) :
    p <+: q ↔ pre t p ≤ pre t q ∧ post t q ≤ post t p := by
  induction t generalizing p q with
  | empty => contradiction
  | node x l r il ir =>
    cases p with
    | nil =>
      have := range hq
      rw [pre, post]
      rw [size] at this
      exact iff_of_true List.nil_prefix (by omega)
    | cons a p =>
      cases q with
      | nil =>
        cases a with
        | false =>
          have := range (t := l) (p := p) hp
          simp only [List.prefix_nil, List.cons_ne_nil, pre,post, false_iff]
          omega
        | true =>
          have := range (t := r) (p := p) hp
          simp only [List.prefix_nil, List.cons_ne_nil, pre,post, false_iff]
          omega
      | cons b q =>
        rw [List.cons_prefix_cons]
        cases a <;> cases b
        · simp [pre,post,il (p := p) (q := q) hp hq]
        · have := range (t := l) (p := p) hp
          have := range (t := r) (p := q) hq
          simp only [Bool.false_eq_true, false_and, pre,post, false_iff]
          omega
        · have := range (t := r) (p := p) hp
          have := range (t := l) (p := q) hq
          simp only [Bool.true_eq_false, false_and, pre,post, false_iff]
          omega
        · simp [pre,post,ir (p := p) (q := q) hp hq]

end Brassard.ExploringGraphs.Trees
