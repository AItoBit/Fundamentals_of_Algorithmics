import Std

/-! # §1.6.1 • The deficient chessboard (Theorem 1.6.1)

A tiling is an actual finite list of L-trominoes. The invariant counts
incidences at *every* point of the ambient grid, including off-board points.
Coordinates start at zero. -/

namespace Brassard.Preliminaries.Tiling

abbrev Point := Nat × Nat

def Inside (x y side : Nat) (p : Point) : Prop :=
  x ≤ p.1 ∧ p.1 < x + side ∧ y ≤ p.2 ∧ p.2 < y + side

instance (x y s : Nat) (p : Point) : Decidable (Inside x y s p) := by
  unfold Inside
  infer_instance

def area (x y s : Nat) (p : Point) := if Inside x y s p then 1 else 0
def dot (p q : Point) := if p = q then 1 else 0

/-- A 2 by 2 square with one of its four points omitted. -/
structure Tile where
  x : Nat
  y : Nat
  gap : Point
  valid : Inside x y 2 gap

def Tile.hit (t : Tile) (p : Point) :=
  if Inside t.x t.y 2 p ∧ p ≠ t.gap then 1 else 0

def count (ts : List Tile) (p : Point) := (ts.map (·.hit p)).sum

def Tileable (x y s : Nat) (h : Point) : Prop :=
  ∃ ts : List Tile, ∀ p : Point, count ts p + dot p h = area x y s p

private theorem bisect (x y m : Nat) (p : Point) :
    area x y (m * 2) p =
    area x y m p + area (x+m) y m p + area x (y+m) m p + area (x+m) (y+m) m p := by
  unfold area Inside
  repeat' first | omega | split

private theorem fourCorners (x y : Nat) (p : Point) :
    area x y 2 p = dot p (x,y) + dot p (x+1,y) + dot p (x,y+1) + dot p (x+1,y+1) := by
  unfold area Inside dot
  simp only [Prod.ext_iff]
  repeat' first | omega | split

private theorem hit_add_gap (t : Tile) (p : Point) :
    t.hit p + dot p t.gap = area t.x t.y 2 p := by
  by_cases e : p = t.gap
  · subst p
    simp [Tile.hit, dot, area, t.valid]
  · simp [Tile.hit, dot, area, e]

/-- Gluing four subboards. The holes in the subboards plus the missing
corner of the central tile are the original hole plus the four corners. -/
private theorem assemble (x y m : Nat) (hm : 0 < m) (h a b c d k : Point)
    (hk : Inside (x+m-1) (y+m-1) 2 k)
    (ta : Tileable x y m a) (tb : Tileable (x+m) y m b)
    (tc : Tileable x (y+m) m c) (td : Tileable (x+m) (y+m) m d)
    (balance : ∀ p, dot p a + dot p b + dot p c + dot p d + dot p k =
      dot p h + dot p (x+m-1,y+m-1) + dot p (x+m,y+m-1) +
        dot p (x+m-1,y+m) + dot p (x+m,y+m)) :
    Tileable x y (m*2) h := by
  obtain ⟨A,hA⟩ := ta
  obtain ⟨B,hB⟩ := tb
  obtain ⟨C,hC⟩ := tc
  obtain ⟨D,hD⟩ := td
  let t : Tile := ⟨x+m-1,y+m-1,k,hk⟩
  refine ⟨t :: (A ++ B ++ C ++ D), fun p => ?_⟩
  have eq := hit_add_gap t p
  change t.hit p + dot p k = area (x+m-1) (y+m-1) 2 p at eq
  rw [fourCorners, show x+m-1+1 = x+m by omega, show y+m-1+1 = y+m by omega] at eq
  rw [bisect, ← hA p, ← hB p, ← hC p, ← hD p]
  simp only [count, List.map_cons, List.map_append, List.sum_cons, List.sum_append_nat]
  specialize balance p
  omega

/-- Theorem 1.6.1, strengthened to arbitrary offsets so the induction
hypothesis applies separately to the four quadrants. -/
theorem deficient_board (n x y : Nat) (h : Point) (hh : Inside x y (2^n) h) :
    Tileable x y (2^n) h := by
  induction n generalizing x y h with
  | zero =>
    refine ⟨[], fun p => ?_⟩
    simp only [Nat.pow_zero, Inside] at hh
    simp [count, area, Inside, dot, Prod.ext_iff]
    repeat' first | omega | split
  | succ n ih =>
    rw [Nat.pow_succ] at hh ⊢
    let m := 2^n
    have hm : 0 < m := Nat.pow_pos (by decide)
    change Inside x y (m*2) h at hh
    unfold Inside at hh
    let a : Point := (x+m-1,y+m-1)
    let b : Point := (x+m,y+m-1)
    let c : Point := (x+m-1,y+m)
    let d : Point := (x+m,y+m)
    have ta := ih x y a (by change Inside x y m a; unfold Inside; dsimp [a]; omega)
    have tb := ih (x+m) y b (by change Inside (x+m) y m b; unfold Inside; dsimp [b]; omega)
    have tc := ih x (y+m) c (by change Inside x (y+m) m c; unfold Inside; dsimp [c]; omega)
    have td := ih (x+m) (y+m) d (by change Inside (x+m) (y+m) m d; unfold Inside; dsimp [d]; omega)
    by_cases hx : h.1 < x+m <;> by_cases hy : h.2 < y+m
    · refine assemble x y m hm h h b c d a ?_ (ih _ _ _ ?_) tb tc td ?_ <;>
        first | (intro p; dsimp [a,b,c,d]; omega) | (unfold Inside; dsimp [a,b,c,d,m] at *; omega)
    · refine assemble x y m hm h a b h d c ?_ ta tb (ih _ _ _ ?_) td ?_ <;>
        first | (intro p; dsimp [a,b,c,d]; omega) | (unfold Inside; dsimp [a,b,c,d,m] at *; omega)
    · refine assemble x y m hm h a h c d b ?_ ta (ih _ _ _ ?_) tc td ?_ <;>
        first | (intro p; dsimp [a,b,c,d]; omega) | (unfold Inside; dsimp [a,b,c,d,m] at *; omega)
    · refine assemble x y m hm h a b c h d ?_ ta tb tc (ih _ _ _ ?_) ?_ <;>
        first | (intro p; dsimp [a,b,c,d]; omega) | (unfold Inside; dsimp [a,b,c,d,m] at *; omega)

end Brassard.Preliminaries.Tiling
