-- Adapted from AItoBit/algorithm-desing-kleinberg, 08_NP_and_Computational_Intractability/SatGadgets.lean
-- (Apache-2.0, revision 28b6b7b1). See the chapter guide for changes.
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-! # Theorem 12.5.19. Reduction from 3-SAT to three-colorability
The six new vertices and twelve inequalities for each clause are exactly
those of Figure 12.9. Only the palette and literal vertices are shared. -/
namespace Fundamentals.Reductions.SatGadgets

open Finset
variable {V : Type} {k : ℕ}

abbrev Lit (V : Type) := V × Bool
abbrev Formula (V : Type) (k : ℕ) := Fin k → Fin 3 → Lit V

def trueAt (v : V → Bool) (x : Lit V) : Prop := v x.1 = x.2

def Sat (F : Formula V k) := ∃ v, ∀ i, ∃ j, trueAt v (F i j)

abbrev Color := Fin 3

def triangle (a b c : Color) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c


/-- The upper triangle a,b,c is followed by d,e,f along the vertical chain. -/
def gadget (T B x y z : Color) : Prop :=
  ∃ a b c d e f : Color,
    triangle a b c ∧ a ≠ x ∧ b ≠ y ∧ c ≠ d ∧ d ≠ B ∧ d ≠ e ∧
    e ≠ z ∧ e ≠ f ∧ f ≠ z ∧ f ≠ T

private theorem colors_of_triangle :
    ∀ T F B a b : Color, triangle T F B → triangle a b B →
      (a = T ∧ b = F) ∨ (a = F ∧ b = T) := by
  unfold triangle
  decide +kernel

private theorem third : ∀ a b c x : Color, triangle a b c → x ≠ a → x ≠ b → x = c := by
  unfold triangle
  decide +kernel

theorem gadget_iff :
    ∀ T F B : Color, triangle T F B → ∀ x y z : Bool,
    gadget T B (if x then T else F) (if y then T else F) (if z then T else F) ↔
      x = true ∨ y = true ∨ z = true := by
  intro T F B tri x y z
  obtain ⟨tf,tb,fb⟩ := tri
  constructor
  · rintro ⟨a,b,c,d,e,f,abc,ax,by',cd,db,de,ez,ef,fz,ft⟩
    by_contra! h
    obtain ⟨x₀,y₀,z₀⟩ := h
    simp [x₀,y₀,z₀] at ax by' ez fz
    have hc := third a b c F abc (Ne.symm ax) (Ne.symm by')
    subst c
    have hd := third F B T d ⟨fb,tf.symm,tb.symm⟩ cd.symm db
    have hf := third T F B f ⟨tf,tb,fb⟩ ft fz
    subst d f
    exact ef (third T F B e ⟨tf,tb,fb⟩ de.symm ez)
  · intro h
    unfold gadget triangle
    cases x <;> cases y <;> cases z
    · simp at h
    · exact ⟨T,B,F,T,F,B,by grind⟩
    · exact ⟨B,F,T,F,T,B,by grind⟩
    · exact ⟨B,F,T,F,B,F,by grind⟩
    · exact ⟨F,B,T,F,T,B,by grind⟩
    · exact ⟨F,B,T,F,B,F,by grind⟩
    · exact ⟨F,B,T,F,T,B,by grind⟩
    · exact ⟨F,B,T,F,B,F,by grind⟩

/-- Edge constraints of the constructed graph: one palette triangle, one
variable triangle per variable, and six auxiliary vertices per clause. -/
def ThreeColorable (F : Formula V k) : Prop :=
  ∃ T Z B : Color, triangle T Z B ∧ ∃ col : Lit V → Color,
    (∀ x, triangle (col (x,true)) (col (x,false)) B) ∧
    ∀ i, gadget T B (col (F i 0)) (col (F i 1)) (col (F i 2))

theorem clause_three {v : V → Bool} (F : Formula V k) (i : Fin k) :
    (∃ j, trueAt v (F i j)) ↔ trueAt v (F i 0) ∨ trueAt v (F i 1) ∨ trueAt v (F i 2) := by
  simp [Fin.exists_fin_succ]

/-- The full three-coloring construction preserves satisfiability. -/
theorem coloring_iff (F : Formula V k) : Sat F ↔ ThreeColorable F := by
  constructor
  · rintro ⟨v, ok⟩
    have tri : triangle 1 0 2 := by unfold triangle; decide
    refine ⟨1,0,2,tri, fun p => if v p.1 == p.2 then 1 else 0, ?_, ?_⟩
    · intro x
      simp only [triangle]
      cases v x <;> simp
    intro i
    apply (gadget_iff 1 0 2 tri _ _ _).mpr
    simpa [trueAt] using (clause_three F i).mp (ok i)
  · rintro ⟨T,Z,B,tri,col,vars,cs⟩
    let v := fun x => decide (col (x,true) = T)
    have translate (p : Lit V) : col p = if v p.1 == p.2 then T else Z := by
      obtain ⟨x,b⟩ := p
      have ne := tri.1
      rcases colors_of_triangle T Z B _ _ tri (vars x) with ⟨a,d⟩ | ⟨a,d⟩ <;>
        cases b <;> simp [v, a, d, ne.symm]
    refine ⟨v, fun i => (clause_three F i).mpr ?_⟩
    have gc := cs i
    rw [translate (F i 0), translate (F i 1), translate (F i 2)] at gc
    simpa [trueAt] using (gadget_iff T Z B tri _ _ _).mp gc

end Fundamentals.Reductions.SatGadgets

