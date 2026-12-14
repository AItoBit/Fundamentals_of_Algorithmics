import Std

/-! # §§9.1, 9.8 • The match game and the minimax principle -/

namespace Brassard.ExploringGraphs.Games

abbrev Table := Nat → Nat → Bool

/-- Zero-based choice k encodes taking k+1 matches. -/
def winStep (t : Table) (i j : Nat) : Bool :=
  (List.range (min i j)).any (fun k =>
    let left := i - (k+1)
    !(t left (min (2*(k+1)) left)))

def recwin : Nat → Table
  | 0 => fun _ _ => false
  | f+1 => winStep (recwin f)

/-- A bottom-up functional table. Adding row n+1 only queries smaller rows. -/
def dynwin : Nat → Table
  | 0 => fun _ _ => false
  | n+1 =>
    let prev := dynwin n
    fun i j => if i = n+1 then winStep prev i j else prev i j

theorem step_ext (a b : Table) (i j : Nat)
    (h : ∀ k < i, ∀ m, a k m = b k m) :
    winStep a i j = winStep b i j := by
  apply Bool.eq_iff_iff.mpr
  simp only [winStep,List.any_eq_true,List.mem_range]
  constructor
  · rintro ⟨k,hk,v⟩
    exact ⟨k,hk, by rwa [← h _ (by omega)]⟩
  · rintro ⟨k,hk,v⟩
    exact ⟨k,hk, by rwa [h _ (by omega)]⟩

theorem recwin_stable (a b i j : Nat) (ha : i ≤ a) (hb : i ≤ b) :
    recwin a i j = recwin b i j := by
  induction a generalizing b i j with
  | zero =>
    have : i = 0 := by omega
    subst i
    cases b <;> simp [recwin,winStep]
  | succ a ih =>
    cases b with
    | zero =>
      have : i = 0 := by omega
      subst i
      simp [recwin,winStep]
    | succ b =>
      rw [recwin,recwin]
      exact step_ext _ _ _ _ (fun k hk m => ih b k m (by omega) (by omega))

theorem dynamic_correct (n i j : Nat) (hi : i ≤ n) : dynwin n i j = recwin i i j := by
  induction n generalizing i j with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    rw [dynwin]
    simp only
    split
    next eq =>
      subst i
      rw [recwin]
      exact step_ext _ _ _ _ (fun k hk m =>
        (ih k m (by omega)).trans (recwin_stable _ _ _ _ (Nat.le_refl _) (by omega)))
    next => exact ih i j (by omega)

/-- A move is winning exactly when it passes a losing state to the opponent. -/
theorem winning_iff (i j : Nat) :
    recwin i i j = true ↔ ∃ k, 1 ≤ k ∧ k ≤ i ∧ k ≤ j ∧
      recwin (i-k) (i-k) (min (2*k) (i-k)) = false := by
  rw [recwin_stable i (i+1) i j (by omega) (by omega), recwin]
  simp only [winStep,List.any_eq_true,List.mem_range,Bool.not_eq_true']
  constructor
  · rintro ⟨k,h,v⟩
    exact ⟨k+1,by omega,by omega,by omega,(recwin_stable _ i _ _ (Nat.le_refl _) (by omega)).trans v⟩
  · rintro ⟨_ | k,h,hi,hj,v⟩
    · omega
    · exact ⟨k,by omega,(recwin_stable i _ _ _ (by omega) (Nat.le_refl _)).trans v⟩

example : recwin 5 5 4 = false := by decide
example : recwin 4 4 2 = true := by decide
example : dynwin 15 13 4 = false := by decide
example : dynwin 15 15 14 = true := by decide

/-- §9.8. White maximizes the score, Black minimizes it. -/
def extreme (white : Bool) (x : Int) : List Int → Int
  | [] => x
  | y :: ys =>
    if white then max y (extreme white x ys)
    else min y (extreme white x ys)

theorem extreme_white (b x : Int) (xs : List Int) :
    b ≤ extreme true x xs ↔ ∃ y ∈ x :: xs, b ≤ y := by
  induction xs with
  | nil => simp [extreme]
  | cons y ys ih =>
    rw [extreme, if_pos rfl]
    have h : b ≤ max y (extreme true x ys) ↔ b ≤ y ∨ b ≤ extreme true x ys := by omega
    rw [h, ih]
    simp only [List.mem_cons]
    constructor
    · rintro (m | ⟨z,e,hz⟩)
      · exact ⟨y,.inr (.inl rfl),m⟩
      · exact ⟨z,e.imp_right Or.inr,hz⟩
    · rintro ⟨z,(rfl|rfl|m),hz⟩
      · exact .inr ⟨_,.inl rfl,hz⟩
      · exact .inl hz
      · exact .inr ⟨_,.inr m,hz⟩

theorem extreme_black (b x : Int) (xs : List Int) :
    b ≤ extreme false x xs ↔ ∀ y ∈ x :: xs, b ≤ y := by
  induction xs with
  | nil => simp [extreme]
  | cons y ys ih =>
    rw [extreme, if_neg (by decide)]
    have h : b ≤ min y (extreme false x ys) ↔ b ≤ y ∧ b ≤ extreme false x ys := by omega
    rw [h,ih]
    simp [and_left_comm]

variable {V : Type} (moves : V → List V) (eval : V → Int)

def minimax : Nat → Bool → V → Int
  | 0, _, x => eval x
  | d+1, white, x =>
    match moves x with
    | [] => eval x
    | y :: ys => extreme white (minimax d (!white) y) (ys.map (minimax d (!white)))

/-- Independent strategy semantics for a threshold, with terminal tests at
both the horizon and positions lacking a legal move. -/
def Forces (b : Int) : Nat → Bool → V → Prop
  | 0, _, x => b ≤ eval x
  | d+1, white, x =>
    if (moves x).isEmpty then b ≤ eval x
    else if white then ∃ y ∈ moves x, Forces b d false y
    else ∀ y ∈ moves x, Forces b d true y

theorem minimax_correct (b : Int) (d : Nat) (white : Bool) (x : V) :
    b ≤ minimax moves eval d white x ↔ Forces moves eval b d white x := by
  induction d generalizing white x with
  | zero => rfl
  | succ d ih =>
    rw [minimax,Forces]
    cases h : moves x with
    | nil => simp
    | cons y ys =>
      cases white
      · simp [extreme_black,ih]
      · simp [extreme_white,ih]
        apply or_congr Iff.rfl
        constructor
        · rintro ⟨_,⟨a,m,rfl⟩,le⟩
          exact ⟨a,m,(ih _ _).mp le⟩
        · rintro ⟨a,m,w⟩
          exact ⟨_,⟨a,m,rfl⟩,(ih _ _).mpr w⟩

inductive Position where
  | leaf (score : Int)
  | node (children : List Position)

def children : Position → List Position
  | .leaf _ => []
  | .node xs => xs

def score : Position → Int
  | .leaf n => n
  | .node _ => 0

def row (xs : List Int) := Position.node (xs.map Position.leaf)

def fig918 : Position :=
  .node [.node [row [-7,5], row [-3], row [10,-20,0]],
    .node [row [-5,10],row [-15,20]],
    .node [row [1],row [6,-8,14],row [-30,0],row [-8,-9]]]

example : (children fig918).map (minimax children score 2 false) = [-3,10,-8] := by decide
example : minimax children score 3 true fig918 = 10 := by decide

end Brassard.ExploringGraphs.Games
