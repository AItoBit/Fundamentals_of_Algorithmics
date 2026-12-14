import ClauseChain
import ThreeColor

/-! # §§12.5.3–4. End-to-end satisfiability and three-colorability

Each clause gets a separate namespace for its fresh bits. Empty clauses
produce contradictory unit clauses, while other short rows repeat their
last literal. At the end we retain only the finitely many variables used. -/
namespace Fundamentals.CnfColor
open ClauseChain Reductions.SatGadgets
variable {V : Type} {k : ℕ}

abbrev NameOf (V : Type) (k : ℕ) := V ⊕ Option (Fin k × ℕ)

def nameAtom (i : Fin k) : Atom V → Lit (NameOf V k)
  | .old (x,b) => (.inl x,b)
  | .aux n b => (.inr (some (i,n)), b)

def pad (i : Fin k) (s : Bool) : List (Atom V) → Fin 3 → Lit (NameOf V k)
  | [] => fun _ => (.inr none,s)
  | [x] => fun _ => nameAtom i x
  | [x,y] => fun j => if j = 0 then nameAtom i x else nameAtom i y
  | x::y::z::_ => fun j => if j = 0 then nameAtom i x
      else if j = 1 then nameAtom i y else nameAtom i z

theorem pad_spec (v : NameOf V k → Bool) (i : Fin k)
    (r : List (Atom V)) (width : r.length ≤ 3) :
    (∀ s, ∃ j, trueAt v (pad i s r j)) ↔
      ∃ a ∈ r, Holds (fun x => v (.inl x)) (fun n => v (.inr (some (i,n)))) a := by
  have h (x : Atom V) : trueAt v (nameAtom i x) ↔
      Holds (fun x => v (.inl x)) (fun n => v (.inr (some (i,n)))) x := by
    cases x with
    | old l => cases l; rfl
    | aux => rfl
  match r with
  | [] => simp [pad,trueAt, Bool.forall_bool]
  | [x] => simp [pad,h]
  | [x,y] => simp [Fin.exists_fin_succ,pad,h]
  | [x,y,z] => simp [Fin.exists_fin_succ,pad,h]
  | _::_::_::_::_ => simp at width

abbrev Row (f : Fin k → List (Literal V)) :=
  (Σ i : Fin k, Fin (encode (f i)).length) × Bool

theorem row_bound (f : Fin k → List (Literal V)) :
    Fintype.card (Row f) ≤ (∑ i, ((f i).length + 1)) * 2 := by
  simp only [Row, Fintype.card_prod, Fintype.card_bool, Fintype.card_sigma, Fintype.card_fin]
  exact Nat.mul_le_mul_right _ (Finset.sum_le_sum fun i _ => (width_and_count _).1)

def atRow (f : Fin k → List (Literal V)) (t : Row f) : Fin 3 → Lit (NameOf V k) :=
  pad t.1.1 t.2 ((encode (f t.1.1)).get t.1.2)

noncomputable def triples (f : Fin k → List (Literal V)) :
    Formula (NameOf V k) (Fintype.card (Row f)) := fun j =>
  atRow f ((Fintype.equivFin (Row f)).symm j)

theorem read_rows (v : NameOf V k → Bool) (f : Fin k → List (Literal V)) :
    (∀ j, ∃ b, trueAt v (triples f j b)) ↔
    ∀ i, Satisfies (fun x => v (.inl x)) (fun n => v (.inr (some (i,n)))) (encode (f i)) := by
  constructor
  · intro h i r hr
    apply (pad_spec v i r ((width_and_count _).2 _ hr)).mp
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hr
    intro s
    have hh := h (Fintype.equivFin (Row f) (⟨i,j⟩,s))
    simp only [triples, Equiv.symm_apply_apply] at hh
    exact hh
  · intro h j
    let t := (Fintype.equivFin (Row f)).symm j
    have mem := List.get_mem (encode (f t.1.1)) t.1.2
    exact (pad_spec v _ _ ((width_and_count _).2 _ mem)).mpr (h t.1.1 _ mem) t.2

theorem to_triples (f : Fin k → List (Literal V)) :
    (∃ v, ∀ i, ∃ a ∈ f i, TrueAt v a) ↔ Sat (triples f) := by
  rw [cnf]
  constructor
  · rintro ⟨v,w,h⟩
    let val : NameOf V k → Bool := Sum.elim v (fun a =>
      match a with
      | none => false
      | some (i,n) => w i n)
    exact ⟨val,(read_rows val f).mpr h⟩
  · rintro ⟨val,h⟩
    exact ⟨fun x => val (.inl x), fun i n => val (.inr (some (i,n))), (read_rows val f).mp h⟩

abbrev Used (F : Formula V k) := Set.range (fun p : Fin k × Fin 3 => (F p.1 p.2).1)

def restrict (F : Formula V k) : Formula (Used F) k :=
  fun i j => (⟨(F i j).1, ⟨(i,j),rfl⟩⟩, (F i j).2)

theorem used_bound (F : Formula V k) :
    Nat.card (Used F) ≤ k*3 := by
  simpa [Nat.card_eq_fintype_card] using
    (Nat.card_le_card_of_surjective (Set.rangeFactorization
      (fun p : Fin k × Fin 3 => (F p.1 p.2).1)) Set.rangeFactorization_surjective)

theorem restrict_sat (F : Formula V k) : Sat F ↔ Sat (restrict F) := by
  classical
  constructor
  · rintro ⟨v,h⟩
    exact ⟨fun x => v x.val,h⟩
  · rintro ⟨v,h⟩
    let u : V → Bool := fun x => if e : x ∈ Used F then v ⟨x,e⟩ else false
    refine ⟨u,fun i => ?_⟩
    obtain ⟨j,hj⟩ := h i
    refine ⟨j,?_⟩
    have mem : (F i j).1 ∈ Used F := ⟨(i,j),rfl⟩
    simpa [trueAt,u,mem,restrict] using hj

/-- All input CNFs, including the empty conjunction and empty clauses.
The finite renumbering is extensional. No runtime bound on choice is used. -/
theorem cnf_to_coloring (f : Fin k → List (Literal V)) :
    (∃ v, ∀ i, ∃ a ∈ f i, TrueAt v a) ↔ ThreeColorable (restrict (triples f)) := by
  rw [to_triples, restrict_sat (triples f), coloring_iff]

end Fundamentals.CnfColor
