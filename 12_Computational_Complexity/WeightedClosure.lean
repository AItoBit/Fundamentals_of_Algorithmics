import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring

/-! # §12.4.3, Theorem 12.4.12. Weighted product and reflexive transitive closure

Relations store all attainable weights, including the empty set for an absent
edge. A relation product joins witnesses and adds costs. The identities below
preserve *every* path cost and therefore preserve the least cost when it exists.
They concern path semantics, independently of any representation of infinity.
-/
namespace Algorithmics.Weighted

abbrev Rel (X Y : Type) := X → Y → ℝ → Prop

inductive Walk {V : Type} (r : Rel V V) : Rel V V where
  | nil (x) : Walk r x x 0
  | cons {x y z a b} : r x y a → Walk r y z b → Walk r x z (a+b)

variable {V X Y : Type} {r : Rel V V} {x y z : V} {u v : ℝ}

theorem Walk.edge (h : r x y u) : Walk r x y u := by
  simpa using Walk.cons h (Walk.nil y)

theorem Walk.append (h : Walk r x y u) (k : Walk r y z v) : Walk r x z (u+v) := by
  induction h with
  | nil => simpa
  | cons e _ ih => rw [add_assoc]; exact .cons e (ih k)

def product {Z : Type} (p : Rel X Y) (q : Rel Y Z) : Rel X Z :=
  fun i j c => ∃ k a b, p i k a ∧ q k j b ∧ c = a+b

-- Problem 12.32. Three copies of the vertex set. There are exactly two
-- edges in any successful walk from the first layer to the third.
inductive Layer (V : Type) where
  | src (x : V)
  | mid (x : V)
  | dst (x : V)

inductive Network (f g : Rel V V) : Rel (Layer V) (Layer V) where
  | first {i k a} : f i k a → Network f g (.src i) (.mid k) a
  | last {k j b} : g k j b → Network f g (.mid k) (.dst j) b

theorem product_by_closure (f g : Rel V V) (i j : V) (c : ℝ) :
    Walk (Network f g) (.src i) (.dst j) c ↔ product f g i j c := by
  constructor
  · intro h
    cases h with
    | cons h₁ h₂ =>
      cases h₁ with
      | first hf =>
        cases h₂ with
        | cons h₃ h₄ =>
          cases h₃ with
          | last hg =>
            cases h₄ with
            | nil => exact ⟨_,_,_,hf,hg,by rw [add_zero]⟩
            | cons bad _ => cases bad
  · rintro ⟨k,a,b,hf,hg,rfl⟩
    exact .cons (.first hf) (.edge (.last hg))

-- Problem 12.33. Decompose a graph into blocks X and Y. First close
-- the X block. An effective Y edge may now be a whole excursion through X.
variable (G : Rel (X ⊕ Y) (X ⊕ Y))
def xx : Rel X X := fun i j => G (.inl i) (.inl j)
def xy : Rel X Y := fun i j => G (.inl i) (.inr j)
def yx : Rel Y X := fun i j => G (.inr i) (.inl j)
def yy : Rel Y Y := fun i j => G (.inr i) (.inr j)

def reduced : Rel Y Y := fun i j w =>
  yy G i j w ∨ product (yx G) (product (Walk (xx G)) (xy G)) i j w

-- After the final Y vertex, stop or enter X for good.
def finishY : Rel Y (X ⊕ Y)
  | i, .inr j, c => i = j ∧ c = 0
  | i, .inl j, c => product (yx G) (Walk (xx G)) i j c

def fromY := product (Walk (reduced G)) (finishY G)

-- After an initial X-only stretch, stop or cross into Y.
def exitX (i : X) (j : X ⊕ Y) (c : ℝ) :=
  (j = .inl i ∧ c = 0) ∨ product (xy G) (fromY G) i j c

def fromX := product (Walk (xx G)) (exitX G)

def blocks : Rel (X ⊕ Y) (X ⊕ Y)
  | .inl i => fromX G i
  | .inr i => fromY G i

variable {G}

private theorem liftX {i j : X} (h : Walk (xx G) i j u) :
    Walk G (.inl i) (.inl j) u := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

private theorem liftY {i j : Y} (h : Walk (reduced G) i j u) :
    Walk G (.inr i) (.inr j) u := by
  induction h with
  | nil => exact .nil _
  | @cons i k j a b e _ ih =>
    rcases e with direct|⟨s,w,d,first,⟨t,c,f,inside,last,rfl⟩,rfl⟩
    · exact .cons direct ih
    · have h₁ : Walk G (.inr i) (.inr k) (w+(c+f)) :=
        .cons first ((liftX inside).append (.edge last))
      exact h₁.append ih

private theorem fromY_sound {i : Y} {j : X ⊕ Y} (h : fromY G i j u) :
    Walk G (.inr i) j u := by
  obtain ⟨k,a,b,start,stop,rfl⟩ := h
  apply (liftY start).append
  cases j with
  | inl j =>
    obtain ⟨s,c,d,e,t,rfl⟩ := stop
    exact .cons e (liftX t)
  | inr j =>
    obtain ⟨rfl,rfl⟩ := stop
    exact .nil _

theorem blocks_sound {i j : X ⊕ Y} (h : blocks G i j u) : Walk G i j u := by
  cases i with
  | inr i => exact fromY_sound h
  | inl i =>
    obtain ⟨k,a,b,start,stop,rfl⟩ := h
    apply (liftX start).append
    rcases stop with ⟨rfl,rfl⟩|⟨s,c,d,e,t,rfl⟩
    · exact .nil _
    · exact .cons e (fromY_sound t)

private theorem y_prepend {i k : Y} {j : X ⊕ Y} (e : reduced G i k u)
    (tail : fromY G k j v) : fromY G i j (u+v) := by
  obtain ⟨s,c,d,t,f,rfl⟩ := tail
  exact ⟨s,u+c,d,.cons e t,f,(add_assoc u c d).symm⟩

private theorem cross_prepend {i : Y} {k : X} {j : X ⊕ Y} (e : yx G i k u)
    (tail : fromX G k j v) : fromY G i j (u+v) := by
  obtain ⟨s,a,b,start,stop,rfl⟩ := tail
  rcases stop with ⟨rfl,rfl⟩|⟨t,c,d,next,rest,rfl⟩
  · exact ⟨i,0,u+a,.nil _,⟨k,u,a,e,start,rfl⟩,by ring⟩
  · have step : reduced G i t (u+(a+c)) :=
      Or.inr ⟨k,u,a+c,e,⟨s,a,c,start,next,rfl⟩,rfl⟩
    rw [← add_assoc a c d,← add_assoc u (a+c) d]
    exact y_prepend step rest

theorem blocks_complete {i j : X ⊕ Y} (h : Walk G i j u) : blocks G i j u := by
  induction h with
  | nil i =>
    cases i with
    | inl i => exact ⟨i,0,0,.nil _,Or.inl ⟨rfl,rfl⟩,by simp⟩
    | inr i => exact ⟨i,0,0,.nil _,⟨rfl,rfl⟩,by simp⟩
  | @cons i k j a b e _ ih =>
    cases i with
    | inl i =>
      cases k with
      | inl k =>
        obtain ⟨s,c,d,t,f,rfl⟩ := ih
        exact ⟨s,a+c,d,.cons e t,f,(add_assoc a c d).symm⟩
      | inr k => exact ⟨i,0,a+b,.nil _,Or.inr ⟨k,a,b,e,ih,rfl⟩,by simp⟩
    | inr i =>
      cases k with
      | inl k => exact cross_prepend (G := G) (i := i) (k := k) e ih
      | inr k => exact y_prepend (G := G) (i := i) (k := k) (.inl e) ih

-- Exactly two smaller closures occur in the block expression, with the
-- remaining operations being products, unions and identity restrictions.
theorem closure_by_products (G : Rel (X ⊕ Y) (X ⊕ Y)) : Walk G = blocks G := by
  funext i j c
  exact propext ⟨blocks_complete,blocks_sound⟩

def Minimum (s : ℝ → Prop) (w : ℝ) := s w ∧ ∀ v, s v → w ≤ v

theorem minimum_product (f g : Rel V V) (i j : V) (c : ℝ) :
    Minimum (Walk (Network f g) (.src i) (.dst j)) c ↔ Minimum (product f g i j) c := by
  simp only [Minimum,product_by_closure]

theorem minimum_closure (G : Rel (X ⊕ Y) (X ⊕ Y)) (i j : X ⊕ Y) (w : ℝ) :
    Minimum (Walk G i j) w ↔ Minimum (blocks G i j) w := by
  rw [closure_by_products]

end Algorithmics.Weighted
