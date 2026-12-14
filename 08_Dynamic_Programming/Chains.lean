import Std

/-! Chapter 8. Optimal parenthesization of matrix products.
Interval [i,j) has matrices with dimensions d i × d (i+1) through
d (j-1) × d j. We count scalar multiplications of the usual dense algorithm. -/
namespace Algorithmics.Dynamic.Chain

inductive Plan where
  | leaf (i : Nat)
  | join (a b : Plan)
  deriving DecidableEq, Repr

abbrev Result := Nat × Plan
abbrev Table := Nat → Nat → Result

/-- All legal parenthesizations and their exact costs. -/
inductive Legal (d : Nat → Nat) : Nat → Nat → Result → Prop
  | leaf (i : Nat) : Legal d i (i+1) (0,.leaf i)
  | join {i k j : Nat} {a b : Result} :
      i < k → k < j → Legal d i k a → Legal d k j b →
      Legal d i j (a.1 + b.1 + d i * d k * d j, .join a.2 b.2)

def Best (d : Nat → Nat) (i j : Nat) (p : Result) :=
  Legal d i j p ∧ ∀ q, Legal d i j q → p.1 ≤ q.1

def pick (f : Nat → Result) : Nat → Result
  | 0 => f 0
  | s+1 =>
    let p := pick f s
    let q := f (s+1)
    if p.1 ≤ q.1 then p else q

theorem pick_spec (f : Nat → Result) (s : Nat) :
    (∃ k ≤ s, pick f s = f k) ∧ ∀ k ≤ s, (pick f s).1 ≤ (f k).1 := by
  induction s with
  | zero =>
    refine ⟨⟨0,Nat.le_refl _,rfl⟩, ?_⟩
    intro k hk
    have he : k = 0 := by omega
    subst k
    exact Nat.le_refl _
  | succ s ih =>
    obtain ⟨⟨k,hk,he⟩,hmin⟩ := ih
    rw [pick]
    split
    · refine ⟨⟨k,by omega,he⟩, ?_⟩
      intro l hl
      by_cases h : l = s+1
      · subst l; assumption
      · exact hmin l (by omega)
    · refine ⟨⟨s+1,Nat.le_refl _,rfl⟩, ?_⟩
      intro l hl
      by_cases h : l = s+1
      · subst l; exact Nat.le_refl _
      · have := hmin l (by omega)
        omega

def candidate (d : Nat → Nat) (t : Table) (i j r : Nat) : Result :=
  let k := i+r+1
  let a := t i k
  let b := t k j
  (a.1+b.1+d i*d k*d j, .join a.2 b.2)

/-- §8.6, Problems 8.21–8.22. Search every cut and retain a complete tree. -/
def cell (d : Nat → Nat) (t : Table) (i j : Nat) : Result :=
  pick (candidate d t i j) (j-i-2)

theorem cell_best (d : Nat → Nat) (t : Table) (i j : Nat) (h : i+2 ≤ j)
    (ih : ∀ k, i < k → k < j → Best d i k (t i k) ∧ Best d k j (t k j)) :
    Best d i j (cell d t i j) := by
  obtain ⟨⟨r,hr,he⟩,hmin⟩ := pick_spec (candidate d t i j) (j-i-2)
  unfold cell
  constructor
  · rw [he]
    obtain ⟨ha,hb⟩ := ih (i+r+1) (by omega) (by omega)
    exact Legal.join (by omega) (by omega) ha.1 hb.1
  · intro q hq
    cases hq with
    | leaf => omega
    | @join _ k _ a b hik hkj ha hb =>
      obtain ⟨ha',hb'⟩ := ih k hik hkj
      have hh := hmin (k-i-1) (by omega)
      simp only [candidate, show i+(k-i-1)+1 = k by omega] at hh
      exact Nat.le_trans hh (Nat.add_le_add_right
        (Nat.add_le_add (ha'.2 a ha) (hb'.2 b hb)) _)

/-- Store the diagonal of width s+2 in a fresh array. Older cells persist.
Only entries strictly above the main diagonal are read by valid queries. -/
def build (d : Nat → Nat) (n : Nat) : Nat → Table
  | 0 => fun i _ => (0,.leaf i)
  | s+1 =>
    let t := build d n s
    let a := Array.ofFn fun i : Fin (n-(s+1)) => cell d t i.val (i.val+s+2)
    fun i j => if j = i+s+2 then a[i]?.getD (0,.leaf i) else t i j

theorem build_best (d : Nat → Nat) (n s i j : Nat) (hij : i < j)
    (hj : j ≤ n) (hs : j ≤ i+s+1) : Best d i j (build d n s i j) := by
  induction s generalizing i j with
  | zero =>
    have : j = i+1 := by omega
    subst j
    refine ⟨.leaf _, ?_⟩
    exact fun _ _ => Nat.zero_le _
  | succ s ih =>
    rw [build]
    by_cases h : j = i+s+2
    · subst j
      simp only [if_true, Array.getElem?_ofFn, dif_pos (show i < n-(s+1) by omega),
        Option.getD_some]
      apply cell_best _ _ _ _ (by omega)
      intro k hk hk'
      exact ⟨ih i k hk (by omega) (by omega), ih k _ hk' hj (by omega)⟩
    · simp only [if_neg h]
      exact ih i j hij hj (by omega)

def solve (d : Nat → Nat) (n : Nat) := build d n (n-1) 0 n

theorem solve_best (d : Nat → Nat) (n : Nat) (h : 0 < n) :
    Best d 0 n (solve d n) := build_best _ _ _ _ _ h (Nat.le_refl _) (by omega)

/-- Figure 8.6. The optimal order is (A(BC))D. -/
theorem four_matrices :
    solve (fun i => [13,5,89,3,34][i]?.getD 0) 4 =
      (2856, .join (.join (.leaf 0) (.join (.leaf 1) (.leaf 2))) (.leaf 3)) := by decide

/-- §8.6 and Problem 8.23. Adding a final matrix creates intervals with
one, two, ..., n-1 cuts. Thus the relevant work counts triples of boundaries. -/
def triangular : Nat → Nat
  | 0 => 0
  | n+1 => triangular n + (n+1)

def cuts : Nat → Nat
  | 0 => 0
  | n+1 => cuts n + triangular n

theorem cuts_exact (n : Nat) : 6*cuts n + n = n^3 := by
  have ht (k : Nat) : 2*triangular k = k*(k+1) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [triangular]; grind
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cuts]
    have := ht n
    grind

/-- §8.7. Calls include the root. Each sublength from 0 to s-1 occurs twice
among immediate children of an interval with s possible cuts. -/
def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum f n + f n

theorem recursive_calls (T : Nat → Nat)
    (h : ∀ s, T s = 1 + 2 * prefixSum T s) (s : Nat) : T s = 3^s := by
  induction s with
  | zero => rw [h]; rfl
  | succ s ih =>
    have hs := h s
    rw [h (s+1), prefixSum, Nat.pow_succ]
    omega

end Algorithmics.Dynamic.Chain
