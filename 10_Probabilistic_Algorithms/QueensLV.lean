import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! # §10.7.1 and Problem 10.29. Las Vegas queens and reservoir sampling

Rows and columns are zero-based. A draw at row r with k candidates
seen so far supplies a uniform integer in [0,k). The safety proof
holds for any draws, even deterministic ones.
-/
namespace Algorithmics.QueensLV

/-- Process the eligible items from oldest to newest, with the newest
item at the head. Only a count and the current choice are carried. -/
def reservoir (draw : ℕ → ℕ) : List α → ℕ × Option α
  | [] => (0, none)
  | x::xs =>
    let (k, old) := reservoir draw xs
    (k+1, if draw (k+1) = 0 then some x else old)

theorem seen (draw : ℕ → ℕ) (xs : List α) :
    (reservoir draw xs).1 = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [reservoir, ih]

theorem selected_mem (draw : ℕ → ℕ) (xs : List α) (y : α)
    (h : (reservoir draw xs).2 = some y) : y ∈ xs := by
  induction xs with
  | nil => simp [reservoir] at h
  | cons x xs ih =>
    simp only [reservoir] at h
    split at h
    · exact List.mem_cons.mpr (Or.inl (Option.some.inj h).symm)
    · exact List.mem_cons.mpr (Or.inr (ih h))

/-- The probability of selecting y. At the k-th eligible item an
independent draw replaces the old sample with probability 1/k.
Otherwise, the old sample is retained with probability (k-1)/k. -/
noncomputable def chance [DecidableEq α] (y : α) : List α → ℝ
  | [] => 0
  | x::xs =>
    ((if x = y then 1 else 0) + xs.length * chance y xs) / (xs.length + 1)

theorem uniform_choice [DecidableEq α] (xs : List α) (h : xs.Nodup) (y : α) :
    chance y xs = if y ∈ xs then 1/(xs.length : ℝ) else 0 := by
  induction xs with
  | nil => simp [chance]
  | cons x xs ih =>
    obtain ⟨hx,hxs⟩ := List.nodup_cons.mp h
    rw [chance, ih hxs, List.length_cons, Nat.cast_add, Nat.cast_one]
    by_cases hxy : x = y
    · subst y; simp [hx]
    · by_cases hy : y ∈ xs
      · have hk : (xs.length : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (List.length_pos_of_mem hy).ne'
        simp [hxy, hy, hk]
      · simp [hxy, Ne.symm hxy, hy]

abbrev Square := ℕ × ℕ
abbrev Board := List Square

/-- Both diagonal tests use addition to avoid truncated subtraction. -/
def separate (a b : Square) : Bool :=
  a.1 != b.1 && a.2 != b.2 && a.1 + a.2 != b.1 + b.2 && a.1 + b.2 != b.1 + a.2

def safe (n : ℕ) (board : Board) : Prop :=
  (∀ a ∈ board, a.1 < n ∧ a.2 < n) ∧ board.Pairwise (fun a b => separate a b = true)

def available (n r : ℕ) (board : Board) :=
  (List.range n).filter (fun col => board.all (separate (r,col)))

theorem uniform_column (n r : ℕ) (board : Board) {col : ℕ}
    (hc : col ∈ available n r board) :
    chance col (available n r board) = 1/((available n r board).length : ℝ) := by
  have hd : (available n r board).Nodup := List.nodup_range.filter _
  rw [uniform_choice _ hd, if_pos hc]

def attempt (n : ℕ) (draw : ℕ → ℕ → ℕ) : ℕ → ℕ → Board → Option Board
  | 0, _, board => some board
  | k+1, row, board =>
    match (reservoir (draw row) (available n row board)).2 with
    | none => none
    | some col => attempt n draw k (row+1) ((row,col)::board)

theorem extend_safe {n r c : ℕ} {board : Board} (hs : safe n board)
    (hr : r < n) (hc : c ∈ available n r board) : safe n ((r,c)::board) := by
  obtain ⟨hc,ha⟩ := List.mem_filter.mp hc
  constructor
  · intro a h
    rcases List.mem_cons.mp h with rfl | hm
    · exact ⟨hr, List.mem_range.mp hc⟩
    · exact hs.1 a hm
  · exact List.pairwise_cons.mpr ⟨List.all_eq_true.mp ha, hs.2⟩

theorem attempt_sound (n : ℕ) (draw : ℕ → ℕ → ℕ) (k row : ℕ) (board result : Board)
    (hs : safe n board) (hr : row+k ≤ n)
    (h : attempt n draw k row board = some result) :
    safe n result ∧ result.length = board.length + k := by
  induction k generalizing row board with
  | zero =>
    simp only [attempt, Option.some.injEq] at h
    subst result
    exact ⟨hs, rfl⟩
  | succ k ih =>
    rw [attempt] at h
    split at h
    · contradiction
    next col he =>
      have hsafe := extend_safe hs (show row < n by omega) (selected_mem _ _ col he)
      obtain ⟨h₁,h₂⟩ := ih (row+1) _ hsafe (by omega) h
      rw [List.length_cons] at h₂
      exact ⟨h₁, by omega⟩

def queens (n : ℕ) (draw : ℕ → ℕ → ℕ) := attempt n draw n 0 []

theorem success (n : ℕ) (draw : ℕ → ℕ → ℕ) (result : Board)
    (h : queens n draw = some result) : safe n result ∧ result.length = n := by
  simpa using attempt_sound n draw n 0 [] result (by simp [safe]) (by omega) h

/-- A reproducible successful trace for the eight queens instance. -/
def exampleDraw (row k : ℕ) :=
  if k = 1 ∨ k = [8,4,1,1,2,1,1,1].getD row 1 then 0 else 1

example : queens 8 exampleDraw =
    some [(7,3),(6,1),(5,6),(4,2),(3,5),(2,7),(1,4),(0,0)] := by decide

end Algorithmics.QueensLV
