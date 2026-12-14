import Mathlib.Tactic

/-! # §12.5.4. The clause chain in Theorem 12.5.17

Each new variable is local to one input clause. The indexed variables
are really pairs (row, position), so different rows cannot interfere.
We allow short clauses and the unsatisfiable empty clause. -/
namespace Fundamentals.ClauseChain

variable {V : Type}
abbrev Literal (V : Type) := V × Bool
abbrev Tape := ℕ → Bool

/-- Auxiliary variables are numbered from zero in each chain. -/
inductive Atom (V : Type) where
  | old (l : Literal V)
  | aux (index : ℕ) (sign : Bool)

/-- The fresh index decreases down the chain. For k ≥ 4 we emit
k−2 clauses and use k−3 fresh bits. -/
def chain (first : Atom V) : List (Literal V) → List (List (Atom V))
  | [] => [[first]]
  | [b] => [[first, .old b]]
  | [b,c] => [[first, .old b, .old c]]
  | b::c::d::rest =>
    [first, .old b, .aux rest.length true] ::
      chain (.aux rest.length false) (c::d::rest)

def encode : List (Literal V) → List (List (Atom V))
  | [] => [[]]
  | a::l => chain (.old a) l

theorem size (a : Atom V) (l : List (Literal V)) :
    (chain a l).length = max 1 (l.length-1) ∧ ∀ r ∈ chain a l, r.length ≤ 3 := by
  induction l generalizing a with
  | nil => simp [chain]
  | cons b l ih =>
    match l with
    | [] => simp [chain]
    | [c] => simp [chain]
    | c::d::rest =>
      obtain ⟨len,hw⟩ := ih (.aux rest.length false)
      rw [chain]
      simp only [List.length_cons, len, List.forall_mem_cons]
      exact ⟨by omega, by simp, hw⟩

theorem width_and_count (l : List (Literal V)) :
    (encode l).length ≤ l.length + 1 ∧ ∀ r ∈ encode l, r.length ≤ 3 := by
  cases l with
  | nil => simp [encode]
  | cons a l =>
    obtain ⟨h,hw⟩ := size (.old a) l
    exact ⟨by rw [encode,h,List.length_cons]; omega,hw⟩

def TrueAt (v : V → Bool) (x : Literal V) := v x.1 = x.2

def Holds (v : V → Bool) (w : Tape) : Atom V → Prop
  | .old x => TrueAt v x
  | .aux n b => w n = b

def Satisfies (v : V → Bool) (w : Tape) (rows : List (List (Atom V))) :=
  ∀ r ∈ rows, ∃ a ∈ r, Holds v w a


/-- Separate the leading atom from the suffix so the induction hypothesis
remains independent of all previously introduced variables. -/
def Good (v : V → Bool) (w : Tape) (p : Prop) : List (Literal V) → Prop
  | [] => p
  | [b] => p ∨ TrueAt v b
  | [b,c] => p ∨ TrueAt v b ∨ TrueAt v c
  | b::c::d::rest =>
    (p ∨ TrueAt v b ∨ w rest.length = true) ∧
      Good v w (w rest.length = false) (c::d::rest)

theorem read_chain (v : V → Bool) (w : Tape) (a : Atom V) (l : List (Literal V)) :
    Satisfies v w (chain a l) ↔ Good v w (Holds v w a) l := by
  induction l generalizing a with
  | nil => simp [chain, Satisfies, Good]
  | cons b l ih =>
    match l with
    | [] => simp [chain,Satisfies,Good,Holds]
    | [c] => simp [chain,Satisfies,Good,Holds]
    | c::d::rest =>
      specialize ih (.aux rest.length false)
      unfold Satisfies at *
      rw [chain,Good,List.forall_mem_cons,ih]
      simp [Holds]

theorem local_bits (v : V → Bool) (p : Prop) (l : List (Literal V)) (w u : Tape)
    (same : ∀ i, i+2 < l.length → w i = u i) :
    Good v w p l ↔ Good v u p l := by
  induction l generalizing p with
  | nil => simp [Good]
  | cons b l ih =>
    match l with
    | [] => simp [Good]
    | [c] => simp [Good]
    | c::d::rest =>
      simp only [List.length_cons] at same
      rw [Good,Good,same rest.length (by omega)]
      exact and_congr_right fun _ => ih _ fun i hi => same i (by simp only [List.length_cons] at hi; omega)

theorem characterize (v : V → Bool) (l : List (Literal V)) (p : Prop) :
    (∃ w : Tape, Good v w p l) ↔ p ∨ ∃ b ∈ l, TrueAt v b := by
  classical
  induction l generalizing p with
  | nil => simp [Good]
  | cons b l ih =>
    match l with
    | [] => simp [Good]
    | [c] => simp [Good]
    | c::d::rest =>
      let tail := c::d::rest
      let i := rest.length
      rw [List.exists_mem_cons_iff]
      constructor
      · rintro ⟨w,hw⟩
        rw [Good] at hw
        have h := (ih _).mp ⟨w, hw.2⟩
        exact hw.1.elim Or.inl (fun h' => h'.elim (fun hb => .inr (.inl hb))
          (fun he => .inr (.inr (h.resolve_left (by simp [he])))))
      · intro h
        let z := decide (¬ (p ∨ TrueAt v b))
        have hz : z = false ∨ ∃ e ∈ tail, TrueAt v e := by
          by_cases h' : p ∨ TrueAt v b
          · exact .inl (by simp [z,h'])
          · exact .inr (by tauto)
        obtain ⟨w,hw⟩ := (ih _).mpr hz
        let u := Function.update w i z
        have hu : u rest.length = z := Function.update_self _ _ _
        refine ⟨u, ?_⟩
        rw [Good, hu]
        refine ⟨?_, (local_bits v _ tail w u ?_).mp hw⟩
        · simp [z]; tauto
        · intro j hj
          simp only [tail, List.length_cons] at hj
          exact (Function.update_of_ne (show j ≠ i by unfold i; omega) _ _).symm

theorem clause (v : V → Bool) (l : List (Literal V)) :
    (∃ w : Tape, Satisfies v w (encode l)) ↔ ∃ a ∈ l, TrueAt v a := by
  cases l with
  | nil => simp [encode,Satisfies]
  | cons a l =>
    simp only [encode, read_chain, characterize, Holds, List.exists_mem_cons_iff]

/-- Every input row has its own fresh tape but uses the same valuation v. -/
theorem cnf {k : ℕ} (f : Fin k → List (Literal V)) :
    (∃ v, ∀ i, ∃ a ∈ f i, TrueAt v a) ↔
    ∃ v, ∃ w : Fin k → Tape, ∀ i, Satisfies v (w i) (encode (f i)) := by
  constructor
  · rintro ⟨v,hv⟩
    choose w hw using fun i => (clause v (f i)).mpr (hv i)
    exact ⟨v,w,hw⟩
  · rintro ⟨v,w,h⟩
    exact ⟨v,fun i => (clause v (f i)).mp ⟨w i,h i⟩⟩

end Fundamentals.ClauseChain
