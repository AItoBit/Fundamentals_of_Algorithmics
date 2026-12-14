import Std
import Mathlib.Data.Nat.Choose.Basic

/-! # §5.8 • Binomial heaps

A tree's indices record its order and winning key. Linking requires a proof
that the winner dominates the losing root. The forest index is the least
available order, so duplicate orders cannot occur. Costs count links. -/

namespace Brassard.DataStructures.Binomial

inductive Shape : Nat → Nat → Type where
  | leaf (x : Nat) : Shape 0 x
  | join {k x y} : Shape k x → Shape k y → y ≤ x → Shape (k+1) x

structure Tree (k : Nat) where
  key : Nat
  body : Shape k key

variable {k x : Nat}

def keys {k x : Nat} : Shape k x → List Nat
  | .leaf x => [x]
  | .join a b _ => keys a ++ keys b

theorem size (a : Shape k x) : (keys a).length = 2^k := by
  induction a with
  | leaf => simp [keys]
  | join _ _ _ i j => simp [keys, i, j, Nat.pow_succ, Nat.mul_two]

theorem dominates (a : Shape k x) : x ∈ keys a ∧ ∀ y ∈ keys a, y ≤ x := by
  induction a with
  | leaf => simp [keys]
  | join _ _ h i j =>
    rw [keys]
    refine ⟨List.mem_append_left _ i.1, fun y hy => ?_⟩
    exact (List.mem_append.mp hy).elim (i.2 y) (fun m => Nat.le_trans (j.2 y m) h)

def level {k x : Nat} : Shape k x → Nat → Nat
  | .leaf _, 0 => 1
  | .leaf _, _+1 => 0
  | .join _ _ _, 0 => 1
  | .join a b _, d+1 => level a (d+1) + level b d

/-- Problem 5.25. Nodes from the losing tree move one level down. -/
theorem level_count (a : Shape k x) (d : Nat) : level a d = Nat.choose k d := by
  induction a generalizing d with
  | leaf => cases d <;> simp [level]
  | join _ _ _ i j =>
    cases d with
    | zero => simp [level]
    | succ d => rw [level, i, j, Nat.choose_succ_succ, Nat.add_comm]

def link (a b : Tree k) : Tree (k+1) :=
  if h : b.key ≤ a.key then ⟨a.key, .join a.body b.body h⟩
  else ⟨b.key, .join b.body a.body (by omega)⟩

theorem link_keys (a b : Tree k) :
    (keys (link a b).body).Perm (keys a.body ++ keys b.body) := by
  unfold link
  by_cases h : b.key ≤ a.key
  · rw [dif_pos h]
    exact .refl _
  rw [dif_neg h]
  · exact List.perm_append_comm

inductive Forest : Nat → Type where
  | nil {k} : Forest k
  | gap {k} : Forest (k+1) → Forest k
  | one {k} : Tree k → Forest (k+1) → Forest k

open Forest

def vals {k : Nat} : Forest k → List Nat
  | nil => []
  | gap f => vals f
  | one t f => keys t.body ++ vals f

def roots {k : Nat} : Forest k → Nat
  | nil => 0
  | gap f => roots f
  | one _ f => 1 + roots f

theorem mass (f : Forest k) : 2^(k + roots f) ≤ (vals f).length + 2^k := by
  induction f with
  | nil => simp [roots,vals]
  | @gap k f ih =>
    rw [roots, vals]
    rw [Nat.add_right_comm, Nat.pow_succ, Nat.pow_succ] at ih
    omega
  | @one k t f ih =>
    rw [roots, ← Nat.add_assoc, vals, List.length_append, size]
    rw [Nat.pow_succ] at ih
    omega

/-- Problem 5.26. The bound also handles the empty forest and singleton. -/
theorem roots_bound (f : Forest 0) : roots f ≤ ((vals f).length+1).log2 := by
  apply (Nat.le_log2 (by omega)).2
  simpa using mass f

def carry {k : Nat} (t : Tree k) : Forest k → Forest k
  | nil => one t nil
  | gap f => one t f
  | one u f => gap (carry (link t u) f)

def links {k : Nat} : Forest k → Nat
  | nil | gap _ => 0
  | one _ f => 1 + links f

theorem carry_keys (f : Forest k) (t : Tree k) :
    (vals (carry t f)).Perm (keys t.body ++ vals f) := by
  induction f with
  | nil => exact .refl _
  | gap => exact .refl _
  | one u f ih =>
    rw [carry, vals, vals, ← List.append_assoc]
    exact (ih _).trans ((link_keys _ _).append_right _)

/-- The token balance is exact. One new tree pays for all carries. -/
theorem accounting (f : Forest k) (t : Tree k) :
    links f + roots (carry t f) = roots f + 1 := by
  induction f with
  | nil => rfl
  | gap => simp [links, carry, roots, Nat.add_comm]
  | one u f ih =>
    specialize ih (link t u)
    simp only [links, carry, roots]
    omega

def insert (x : Nat) (f : Forest 0) := carry ⟨x, .leaf x⟩ f

theorem insert_keys (f : Forest 0) (x : Nat) :
    (vals (insert x f)).Perm (x :: vals f) := carry_keys f ⟨x, .leaf x⟩

def sequenceCost (f : Forest 0) : List Nat → Nat
  | [] => 0
  | x :: xs => 1 + links f + sequenceCost (insert x f) xs

/-- Problem 5.27. Includes one unit of fixed overhead per insertion. -/
theorem amortized (xs : List Nat) (f : Forest 0) :
    sequenceCost f xs ≤ 2 * xs.length + roots f := by
  induction xs generalizing f with
  | nil => simp [sequenceCost]
  | cons x xs ih =>
    specialize ih (insert x f)
    have h : links f + roots (insert x f) = roots f + 1 := accounting _ ⟨x, .leaf x⟩
    rw [sequenceCost, List.length_cons]
    omega

/-- Binary addition of forest digits. Carry propagation starts in the next slot. -/
def meld {k : Nat} : Forest k → Forest k → Forest k
  | nil, g => g
  | gap f, nil => gap f
  | one t f, nil => one t f
  | gap f, gap g => gap (meld f g)
  | gap f, one u g => one u (meld f g)
  | one t f, gap g => one t (meld f g)
  | one t f, one u g => gap (carry (link t u) (meld f g))

theorem meld_keys (f g : Forest k) : (vals (meld f g)).Perm (vals f ++ vals g) := by
  induction f with
  | nil => exact .refl _
  | gap f ih =>
    cases g with
    | nil => simp [meld, vals]
    | gap g => exact ih g
    | one u g =>
      exact ((ih g).append_left (keys u.body)).trans (List.perm_append_comm_assoc _ _ _)
  | one t f ih =>
    cases g with
    | nil => simp [meld, vals]
    | gap g =>
      simp only [meld, vals, List.append_assoc]
      exact (ih g).append_left _
    | one u g =>
      rw [meld, vals]
      refine (carry_keys _ _).trans (((link_keys t u).append (ih g)).trans ?_)
      simp only [vals, List.append_assoc]
      exact (List.perm_append_comm_assoc _ _ _).append_left _

def meldLinks {k : Nat} : Forest k → Forest k → Nat
  | nil, _ | gap _, nil | one _ _, nil => 0
  | gap f, gap g | gap f, one _ g | one _ f, gap g => meldLinks f g
  | one _ f, one _ g => 1 + meldLinks f g + links (meld f g)

theorem meld_accounting (f g : Forest k) :
    meldLinks f g + roots (meld f g) = roots f + roots g := by
  induction f with
  | nil => simp [meldLinks, meld, roots]
  | gap f ih =>
    cases g with
    | nil => simp [meldLinks, meld, roots]
    | gap g => exact ih g
    | one u g =>
      specialize ih g
      simp only [meldLinks, meld, roots]
      omega
  | one t f ih =>
    cases g with
    | nil => simp [meldLinks, meld, roots]
    | gap g =>
      specialize ih g
      simp only [meldLinks, meld, roots]
      omega
    | one u g =>
      specialize ih g
      have := accounting (meld f g) (link t u)
      simp only [meldLinks, meld, roots]
      omega

theorem meld_bound (f g : Forest 0) :
    meldLinks f g ≤ ((vals f).length+1).log2 + ((vals g).length+1).log2 := by
  have := roots_bound f
  have := roots_bound g
  have := meld_accounting f g
  omega

/-- Detach the root and put the children back in increasing order. -/
def peel {k x : Nat} : Shape k x → Forest k → Forest 0
  | .leaf _, f => f
  | .join a b _, f => peel a (one ⟨_,b⟩ f)

theorem peel_keys (a : Shape k x) (f : Forest k) :
    x :: vals (peel a f) = keys a ++ vals f := by
  induction a with
  | leaf => rfl
  | join a b h ih _ => rw [peel, ih, vals, keys, List.append_assoc]

theorem peel_count (a : Shape k x) (f : Forest k) : roots (peel a f) = k + roots f := by
  induction a with
  | leaf => simp [peel]
  | join a b h ih _ => rw [peel, ih, roots, Nat.add_assoc]

/-- Scan the roots to recompute the maximum. Zero is also the empty default. -/
def best {k : Nat} : Forest k → Nat
  | nil => 0
  | gap f => best f
  | one t f => max t.key (best f)

def HasRoot {k : Nat} (x : Nat) : Forest k → Prop
  | nil => False
  | gap f => HasRoot x f
  | one t f => x = t.key ∨ HasRoot x f

theorem best_empty (f : Forest k) (e : vals f = []) : best f = 0 := by
  induction f with
  | nil => rfl
  | gap g i => exact i e
  | one u g _ =>
    have m : u.key ∈ vals (one u g) := List.mem_append_left (vals g) (dominates u.body).1
    rw [e] at m
    contradiction

theorem best_spec (f : Forest k) :
    (vals f ≠ [] → HasRoot (best f) f) ∧ ∀ y ∈ vals f, y ≤ best f := by
  induction f with
  | nil => simp [vals]
  | gap f ih => exact ih
  | one t f ih =>
    rw [vals, best, HasRoot]
    constructor
    · intro _
      by_cases h : best f ≤ t.key
      · exact .inl (Nat.max_eq_left h)
      · rw [Nat.max_eq_right (by omega)]
        right
        apply ih.1
        intro e
        have := best_empty f e
        omega
    · intro y hy
      rcases List.mem_append.mp hy with m | m
      · exact Nat.le_trans ((dominates t.body).2 _ m) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ih.2 _ m) (Nat.le_max_right _ _)

def cut {k : Nat} (x : Nat) : Forest k → Forest k × Forest 0
  | nil => (nil, nil)
  | gap f =>
    let p := cut x f
    (gap p.1, p.2)
  | one t f =>
    if x = t.key then (gap f, peel t.body nil)
    else
      let p := cut x f
      (one t p.1, p.2)

theorem cut_keys (f : Forest k) (p : HasRoot x f) :
    (x :: (vals (cut x f).1 ++ vals (cut x f).2)).Perm (vals f) := by
  induction f with
  | nil => contradiction
  | gap f ih => exact ih p
  | one t f ih =>
    rw [cut]
    split
    next e =>
      subst x
      simp only [vals]
      refine (List.perm_append_comm.cons t.key).trans ?_
      have q := peel_keys t.body nil
      rw [vals, List.append_nil] at q
      rw [← List.cons_append, q]
    next e =>
      rw [HasRoot] at p
      simp only [vals, List.append_assoc]
      exact List.perm_middle.symm.trans ((ih (p.resolve_left e)).append_left _)

def deleteMax (f : Forest 0) : Forest 0 :=
  let p := cut (best f) f
  meld p.1 p.2

theorem deleteMax_spec (f : Forest 0) (hn : vals f ≠ []) :
    (best f :: vals (deleteMax f)).Perm (vals f) ∧
    ∀ y ∈ vals (deleteMax f), y ≤ best f := by
  have pm : (best f :: vals (deleteMax f)).Perm (vals f) :=
    ((meld_keys _ _).cons _).trans (cut_keys f ((best_spec f).1 hn))
  exact ⟨pm, fun y hy => (best_spec f).2 _ (pm.mem_iff.mp (List.mem_cons_of_mem _ hy))⟩

example : best (insert 5 (insert 3 (insert 8 nil))) = 8 := by decide
example : best (deleteMax (insert 5 (insert 3 (insert 8 nil)))) = 5 := by decide

end Brassard.DataStructures.Binomial
