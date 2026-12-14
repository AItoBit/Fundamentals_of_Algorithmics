import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! # §§9.3–9.5 • Depth-first and breadth-first graph search

With a stack or queue, mark a vertex when it first leaves the worklist.
Duplicate entries therefore cost a mark test but never rescan a row.
The operation count records worklist removals, not Lean's cost for list
concatenation, fuel computation, or immutable set updates. -/

namespace Brassard.ExploringGraphs

variable {V : Type} [DecidableEq V]

inductive Mode where
  | dfs
  | bfs
  deriving DecidableEq

def schedule (mode : Mode) (row q : List V) : List V :=
  match mode with
  | .dfs => row ++ q
  | .bfs => q ++ row

omit [DecidableEq V] in
theorem mem_schedule (mode : Mode) (row q : List V) (x : V) :
    x ∈ schedule mode row q ↔ x ∈ row ∨ x ∈ q := by
  cases mode <;> simp [schedule, or_comm]

omit [DecidableEq V] in
theorem length_schedule (mode : Mode) (row q : List V) :
    (schedule mode row q).length = row.length + q.length := by
  cases mode <;> simp [schedule, Nat.add_comm]

inductive Reach (g : V → List V) (starts : List V) : V → Prop where
  | seed {x} : x ∈ starts → Reach g starts x
  | step {x y} : Reach g starts x → y ∈ g x → Reach g starts y

structure Trace (V : Type) where
  order : List V
  pops : Nat

def run (mode : Mode) (g : V → List V) : Nat → Finset V → List V → Trace V
  | 0, _, _ => ⟨[],0⟩
  | _+1, _, [] => ⟨[],0⟩
  | f+1, todo, x :: q =>
    if x ∈ todo then
      let r := run mode g f (todo.erase x) (schedule mode (g x) q)
      ⟨x :: r.order, r.pops + 1⟩
    else
      let r := run mode g f todo q
      ⟨r.order,r.pops + 1⟩

def budget (g : V → List V) (todo : Finset V) (q : List V) :=
  q.length + ∑ x ∈ todo, (g x).length

structure Valid (g : V → List V) (starts : List V) (todo : Finset V)
    (q : List V) (r : Trace V) : Prop where
  fresh : ∀ x ∈ r.order, x ∈ todo
  once : r.order.Nodup
  sound : ∀ x ∈ r.order, Reach g starts x
  covers : ∀ x ∈ q, x ∈ todo → x ∈ r.order
  closed : ∀ x ∈ r.order, ∀ y ∈ g x, y ∈ todo → y ∈ r.order
  cost : r.pops = q.length + (r.order.map (fun x => (g x).length)).sum

omit [DecidableEq V] in
theorem valid_empty (g : V → List V) (starts : List V) (todo : Finset V) :
    Valid g starts todo [] ⟨[],0⟩ := by
  constructor <;> simp

theorem run_spec (mode : Mode) (g : V → List V) (starts : List V)
    (f : Nat) (todo : Finset V) (q : List V) (enough : budget g todo q ≤ f)
    (safe : ∀ x ∈ q, Reach g starts x) : Valid g starts todo q (run mode g f todo q) := by
  induction f generalizing todo q with
  | zero =>
    cases q with
    | nil => exact valid_empty _ _ _
    | cons => simp [budget] at enough
  | succ f ih =>
    cases q with
    | nil => exact valid_empty _ _ _
    | cons x q =>
      have sx := safe x List.mem_cons_self
      have sq : ∀ y ∈ q, Reach g starts y :=
        fun y m => safe y (List.mem_cons_of_mem _ m)
      rw [run]
      by_cases hx : x ∈ todo
      · rw [if_pos hx]
        have e : budget g (todo.erase x) (schedule mode (g x) q) ≤ f := by
          have hs := Finset.add_sum_erase todo (fun i => (g i).length) hx
          dsimp only at hs
          simp only [budget, List.length_cons, length_schedule] at enough ⊢
          omega
        have s : ∀ y ∈ schedule mode (g x) q, Reach g starts y := by
          intro y hy
          exact ((mem_schedule _ _ _ _).mp hy).elim (Reach.step sx) (sq y)
        have v := ih _ _ e s
        generalize hr : run mode g f (todo.erase x) (schedule mode (g x) q) = r at v ⊢
        have fresh : x ∉ r.order := fun m => (Finset.mem_erase.mp (v.fresh _ m)).1 rfl
        constructor
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | m
          · exact hx
          · exact (Finset.mem_erase.mp (v.fresh _ m)).2
        · exact List.nodup_cons.mpr ⟨fresh, v.once⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | m
          · exact sx
          · exact v.sound y m
        · intro y hy ht
          apply List.mem_cons.mpr
          by_cases eq : y = x
          · exact .inl eq
          · exact .inr (v.covers y ((mem_schedule _ _ _ _).2
              (.inr ((List.mem_cons.mp hy).resolve_left eq))) (Finset.mem_erase.mpr ⟨eq,ht⟩))
        · intro y hy z hz ht
          apply List.mem_cons.mpr
          by_cases eq : z = x
          · exact .inl eq
          right
          have t := Finset.mem_erase.mpr ⟨eq,ht⟩
          rcases List.mem_cons.mp hy with rfl | m
          · exact v.covers z ((mem_schedule _ _ _ _).2 (.inl hz)) t
          · exact v.closed y m z hz t
        · simp only [v.cost, length_schedule, List.length_cons, List.map_cons,List.sum_cons]
          omega
      · rw [if_neg hx]
        have e : budget g todo q ≤ f := by
          simp only [budget, List.length_cons] at enough ⊢
          omega
        have v := ih _ _ e sq
        refine ⟨v.fresh, v.once, v.sound, ?_, v.closed, ?_⟩
        · intro y hy ht
          rcases List.mem_cons.mp hy with rfl | m
          · contradiction
          · exact v.covers y m ht
        · simp only [v.cost, List.length_cons]
          omega

def explore (mode : Mode) (g : V → List V) (vertices : Finset V) (starts : List V) :=
  run mode g (budget g vertices starts) vertices starts

theorem explore_spec (mode : Mode) (g : V → List V) (vs : Finset V) (starts : List V) :
    Valid g starts vs starts (explore mode g vs starts) :=
  run_spec _ _ _ _ _ _ (Nat.le_refl _) (fun _ m => .seed m)

/-- From any seeds, including a single source, exactly the reachable vertices
are visited. The domain can be any finite set covering the reachable part. -/
theorem reachable_iff (mode : Mode) (g : V → List V) (vs : Finset V) (starts : List V)
    (domain : ∀ x, Reach g starts x → x ∈ vs) (x : V) :
    x ∈ (explore mode g vs starts).order ↔ Reach g starts x := by
  have v := explore_spec mode g vs starts
  refine ⟨v.sound x, fun h => ?_⟩
  induction h with
  | seed m => exact v.covers _ m (domain _ (.seed m))
  | step h m ih => exact v.closed _ ih _ m (domain _ (.step h m))

/-- The outer loop contributes one request per vertex. Every adjacency
entry produces exactly one more request, including loops and duplicates. -/
theorem full_cost (mode : Mode) (g : V → List V) (vs : Finset V)
    (starts : List V) (h : ∀ x, x ∈ starts ↔ x ∈ vs) (d : starts.Nodup) :
    (explore mode g vs starts).order.Perm starts ∧
    (explore mode g vs starts).pops = starts.length + (starts.map (fun x => (g x).length)).sum := by
  have v := explore_spec mode g vs starts
  have p := (List.perm_ext_iff_of_nodup v.once d).mpr (fun x =>
    ⟨fun m => (h x).mpr (v.fresh x m), fun m => v.covers x m ((h x).mp m)⟩)
  exact ⟨p, v.cost.trans (congrArg (starts.length + ·) (p.map _).sum_eq)⟩

/-- §9.3.1. Vertex deletion gives a direct, slower articulation test.
The graph is assumed connected and undirected for this interpretation. -/
def without (g : V → List V) (v x : V) : List V :=
  if x = v then [] else (g x).filter (· != v)

def separates [Fintype V] (g : V → List V) (v x y : V) : Bool :=
  decide (x ≠ v ∧ y ≠ v ∧ y ∉ (explore .dfs (without g v) Finset.univ [x]).order)

theorem separates_spec [Fintype V] (g : V → List V) (v x y : V) :
    separates g v x y = true ↔ x ≠ v ∧ y ≠ v ∧ ¬ Reach (without g v) [x] y := by
  rw [separates, decide_eq_true_iff, reachable_iff _ _ _ _ (fun _ _ => Finset.mem_univ _)]

/-- Figure 9.3. Undirected adjacency lists in numerical order. -/
def fig93 : Nat → List Nat
  | 1 => [2,3,4]
  | 2 => [1,3,5,6]
  | 3 => [1,2,6]
  | 4 => [1,7,8]
  | 5 => [2,6]
  | 6 => [2,3,5]
  | 7 => [4,8]
  | 8 => [4,7]
  | _ => []

example : (run .dfs fig93 32 {1,2,3,4,5,6,7,8} [1]).order = [1,2,3,6,5,4,7,8] := by decide
example : (run .bfs fig93 32 {1,2,3,4,5,6,7,8} [1]).order = [1,2,3,4,5,6,7,8] := by decide

end Brassard.ExploringGraphs
