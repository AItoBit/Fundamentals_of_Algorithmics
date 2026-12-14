import Std

/-! # §4.5. Average-case analysis of insertion sort

Use the chapter's uniform partial-rank model for distinct keys. At length i
there are i possibilities. Index them by d = i - k, the number of earlier
keys strictly greater than the arriving key of one-based partial rank k.
The test executes once for each shift and once more to stop. The list
below keeps repetitions, so equally costly rank histories are still counted
separately. All averages are stated after clearing positive denominators.
-/
namespace Algorithmics.Average

def tests (i k : Nat) := i - k + 1

/-- Generate the possible additional costs in decreasing order of rank. -/
def stage (i : Nat) := (List.range i).map (fun d => d + 1)

theorem partial_rank (i k : Nat) (hk : 1 ≤ k) (hki : k ≤ i) :
    tests i k ∈ stage i := by
  apply List.mem_map.mpr
  exact ⟨i-k, List.mem_range.mpr (by omega), rfl⟩

private theorem sum_append (xs ys : List Nat) : (xs ++ ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

/-- At stage i ≥ 1 the mean test count is (i+1)/2. -/
theorem stage_sum (i : Nat) : 2 * (stage i).sum = i * (i+1) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have step : stage (i+1) = stage i ++ [i+1] := by simp [stage, List.range_succ]
    rw [step, sum_append]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    grind

theorem stage_length (i : Nat) : (stage i).length = i := by simp [stage]

def extend (xs ys : List Nat) := xs.flatMap (fun x => ys.map (fun y => x+y))

theorem length_extend (xs ys : List Nat) :
    (extend xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [extend]
  | cons x xs ih =>
    change ((ys.map (fun y => x+y)) ++ extend xs ys).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons]
    grind

private theorem shift_sum (ys : List Nat) (x : Nat) :
    (ys.map (fun y => x+y)).sum = x * ys.length + ys.sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; grind

theorem sum_extend (xs ys : List Nat) :
    (extend xs ys).sum = xs.sum * ys.length + xs.length * ys.sum := by
  induction xs with
  | nil => simp [extend]
  | cons x xs ih =>
    change ((ys.map (fun y => x+y)) ++ extend xs ys).sum = _
    rw [sum_append, shift_sum, ih, List.sum_cons, List.length_cons]
    grind

/-- Uniform product of the rank choices. The first key has no insertion loop. -/
def costs : Nat → List Nat
  | 0 => [0]
  | 1 => [0]
  | n+2 => extend (costs (n+1)) (stage (n+2))

def factorial : Nat → Nat
  | 0 => 1
  | n+1 => factorial n * (n+1)

theorem histories (n : Nat) : (costs n).length = factorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n => rw [costs, length_extend, stage_length, ih]; rfl

theorem histories_pos (n : Nat) : 0 < (costs n).length := by
  rw [histories]
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos ih (Nat.succ_pos n)

/-- For n ≥ 1, total cost / n! = (n-1)(n+4)/4. -/
theorem average_tests (n : Nat) :
    4 * (costs n).sum = (costs n).length * (n-1) * (n+4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rw [costs, sum_extend, length_extend, stage_length]
      simp only [Nat.succ_sub_one] at ih ⊢
      have h := stage_sum (n+2)
      grind

/-- Explicit quadratic bounds on the mean, for n ≥ 2. -/
theorem average_quadratic (n : Nat) (hn : 2 ≤ n) :
    (costs n).length * n^2 ≤ 4 * (costs n).sum ∧
    4 * (costs n).sum ≤ 3 * (costs n).length * n^2 := by
  rw [average_tests]
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
  subst n
  simp only [Nat.succ_sub_one]
  constructor <;> grind

/-- Problems 4.14–15. Every insertion must perform its final test. -/
theorem best_lower (n : Nat) (ks : Nat → Nat) :
    n ≤ ((List.range n).map (fun j => tests (j+2) (ks j))).sum := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [List.range_succ, List.map_append, sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tests] at *
    omega

/-- A sorted input realizes the lower bound for n+1 elements. -/
theorem best_attained (n : Nat) :
    ((List.range n).map (fun j => tests (j+2) (j+2))).sum = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, sum_append, ih]; simp [tests]

example : costs 3 = [2,3,4,3,4,5] := by decide

end Algorithmics.Average
