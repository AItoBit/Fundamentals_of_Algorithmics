-- Adapted from AItoBit/algorithm-desing-kleinberg, 04_Greedy_Algorithms/SpanningTree.lean
-- (Apache-2.0, revision 28b6b7b1). See the chapter guide for changes.
import Mathlib.Tactic

/-! # §6.3. Minimum spanning trees

Edges have identities, so parallel edges are allowed. A two-coloring is
constant on each connected component exactly when it respects every edge.
We use this cut formulation to exchange edges without assuming unique paths.
The primary objective is minimum total length. Among equally cheap networks
we minimize the edge count. This treats zero lengths and ties explicitly.
-/

namespace Fundamentals.Greedy.SpanningTree
open Finset
open scoped Classical
variable {E V : Type}

structure Graph (E V : Type) where
  edges : Finset E
  a : E → V
  b : E → V
  cost : E → ℝ

namespace Graph
variable (G : Graph E V) {S T : Finset E} {e f : E}

def Same (p : V → Prop) (e : E) := p (G.a e) ↔ p (G.b e)
def Respects (S : Finset E) (p : V → Prop) := ∀ f ∈ S, G.Same p f
def Joins (S : Finset E) (e : E) := ∀ p, G.Respects S p → G.Same p e
def Connected (S : Finset E) := ∀ p, G.Respects S p → ∀ u v, p u ↔ p v

inductive Walk (S : Finset E) (x : V) : V → Prop where
  | start : Walk S x x
  | forward (f : E) (h : f ∈ S) : Walk S x (G.a f) → Walk S x (G.b f)
  | backward (f : E) (h : f ∈ S) : Walk S x (G.b f) → Walk S x (G.a f)

theorem joins_iff : G.Joins S e ↔ G.Walk S (G.a e) (G.b e) := by
  constructor
  · intro h
    exact (h (G.Walk S (G.a e)) (fun f hf => ⟨.forward f hf, .backward f hf⟩)).mp .start
  · intro h p hp
    unfold Same
    generalize G.b e = y at h ⊢
    induction h with
    | start => rfl
    | forward f hf _ ih => exact ih.trans (hp f hf)
    | backward f hf _ ih => exact ih.trans (hp f hf).symm

def Tree (T : Finset E) := G.Connected T ∧ ∀ e ∈ T, ¬ G.Connected (T.erase e)
def Minimum (T : Finset E) :=
  T ⊆ G.edges ∧ G.Connected T ∧
  ∀ S ⊆ G.edges, G.Connected S → ∑ f ∈ T, G.cost f ≤ ∑ f ∈ S, G.cost f

theorem exists_minimum (h : G.Connected G.edges) : ∃ T, G.Minimum T := by
  let family := G.edges.powerset.filter G.Connected
  have he : G.edges ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), h⟩
  obtain ⟨T, ht, opt⟩ := exists_min_image family (fun S => ∑ f ∈ S, G.cost f) ⟨_, he⟩
  exact ⟨T, mem_powerset.mp (mem_filter.mp ht).1, (mem_filter.mp ht).2,
    fun S hs hc => opt S (mem_filter.mpr ⟨mem_powerset.mpr hs, hc⟩)⟩

theorem exchange (ht : G.Connected T) (h : G.Joins (insert e (T.erase f)) f) :
    G.Connected (insert e (T.erase f)) := by
  intro p hp
  apply ht p
  intro g hg
  by_cases eq : g = f
  · subst g
    exact h p hp
  · exact hp g (mem_insert_of_mem (mem_erase.mpr ⟨eq,hg⟩))

/-- If f is indispensable for a connection, inserting that connection
reconnects the endpoints of f. The auxiliary cut is a symmetric difference. -/
theorem pivot (h : G.Joins S e) (hn : ¬ G.Joins (S.erase f) e) :
    G.Joins (insert e (S.erase f)) f := by
  unfold Joins at hn
  push_neg at hn
  obtain ⟨p,hp,he⟩ := hn
  have hf : ¬ G.Same p f := by
    intro hpf
    apply he
    apply h p
    intro g hg
    by_cases eq : g = f
    · exact eq.symm ▸ hpf
    · exact hp g (mem_erase.mpr ⟨eq,hg⟩)
  intro q hq
  have qe := hq e (mem_insert_self _ _)
  by_contra qf
  have hx : G.Same (fun x => p x ↔ q x) e := by
    apply h
    intro g hg
    by_cases eq : g = f
    · subst g
      unfold Same at *
      tauto
    · have a := hp g (mem_erase.mpr ⟨eq,hg⟩)
      have b := hq g (mem_insert_of_mem (mem_erase.mpr ⟨eq,hg⟩))
      exact iff_congr a b
  unfold Same at hx qe he
  tauto

/-- A spanning subgraph of a tree must already contain every tree edge. -/
theorem eq_tree (tree : G.Tree T) (sub : S ⊆ T) (conn : G.Connected S) : S = T := by
  refine Subset.antisymm sub ?_
  intro f hf
  by_contra hn
  apply tree.2 f hf
  exact fun p hp => conn p (fun g hg => hp g
    (mem_erase.mpr ⟨fun eq => hn (eq ▸ hg), sub hg⟩))

/-- The scan skips edges whose endpoints are already joined. Prim's choice
uses a frontier which is a union of current components. -/
def Kruskal (S : Finset E) (e : E) :=
  e ∈ G.edges ∧ ¬ G.Joins S e ∧
  ∀ f ∈ G.edges, ¬ G.Joins S f → G.cost e ≤ G.cost f
def Prim (S : Finset E) (e : E) :=
  e ∈ G.edges ∧ ∃ p, G.Respects S p ∧ ¬ G.Same p e ∧
    ∀ f ∈ G.edges, ¬ G.Same p f → G.cost e ≤ G.cost f

theorem kruskal_choice (h : G.Kruskal S e) : G.Prim S e := by
  obtain ⟨he, hn, hmin⟩ := h
  unfold Joins at hn
  push_neg at hn
  obtain ⟨p,hp,hx⟩ := hn
  exact ⟨he,p,hp,hx,fun f hf hxf => hmin f hf (fun j => hxf (j p hp))⟩

inductive Grow (rule : Finset E → E → Prop) : Finset E → Prop where
  | start : Grow rule ∅
  | add {A e} : Grow rule A → rule A e → Grow rule (insert e A)

theorem grow_terminates {S : Finset E} (hg : G.Connected G.edges) (sub : S ⊆ G.edges)
    (run : Grow G.Kruskal S) : ∃ T, Grow G.Kruskal T ∧ G.Connected T := by
  by_cases done : G.Connected S
  · exact ⟨_,run,done⟩
  let choices := G.edges.filter fun e => ¬ G.Joins S e
  have someChoice : choices.Nonempty := by
    by_contra hn
    apply done
    intro p hp
    apply hg p
    intro f hf
    by_contra hx
    exact hn ⟨f,mem_filter.mpr ⟨hf,fun j => hx (j p hp)⟩⟩
  obtain ⟨e,he,hmin⟩ := exists_min_image choices G.cost someChoice
  obtain ⟨eg,hne⟩ := mem_filter.mp he
  have hs : e ∉ S := fun h => hne (fun p hp => hp e h)
  have hc : G.Kruskal S e := ⟨eg,hne,fun f hf hn => hmin f (mem_filter.mpr ⟨hf,hn⟩)⟩
  exact grow_terminates hg (insert_subset eg sub) (run.add hc)
termination_by G.edges.card - S.card
decreasing_by
  have h := card_le_card (insert_subset eg sub)
  rw [card_insert_of_notMem hs] at h ⊢
  omega

/-- Prim's actual frontier consists of vertices reachable from a fixed root. -/
def Reached (root : V) (S : Finset E) (x : V) := G.Walk S root x

theorem reached_respects (root : V) (S : Finset E) :
    G.Respects S (G.Reached root S) := fun f hf => ⟨.forward f hf,.backward f hf⟩

theorem reached_all (root : V) (S : Finset E) :
    G.Connected S ↔ ∀ x, G.Reached root S x := by
  constructor
  · intro h x
    exact (h _ (G.reached_respects root S) root x).mp .start
  · intro h p hp x y
    have same (z : V) : p root ↔ p z := by
      have hz := h z
      unfold Reached at hz
      induction hz with
      | start => rfl
      | forward f hf _ ih => exact ih.trans (hp f hf)
      | backward f hf _ ih => exact ih.trans (hp f hf).symm
    exact (same x).symm.trans (same y)

def FromRoot (root : V) (S : Finset E) (e : E) :=
  e ∈ G.edges ∧ ¬ G.Same (G.Reached root S) e ∧
  ∀ f ∈ G.edges, ¬ G.Same (G.Reached root S) f → G.cost e ≤ G.cost f

theorem rooted_safe (root : V) (h : G.FromRoot root S e) : G.Prim S e :=
  ⟨h.1,_,G.reached_respects root S,h.2.1,h.2.2⟩

theorem prim_terminates (root : V) {S : Finset E} (hg : G.Connected G.edges)
    (sub : S ⊆ G.edges) (run : Grow (G.FromRoot root) S) :
    ∃ T, Grow (G.FromRoot root) T ∧ G.Connected T := by
  by_cases done : G.Connected S
  · exact ⟨_,run,done⟩
  let choices := G.edges.filter fun e => ¬ G.Same (G.Reached root S) e
  have someChoice : choices.Nonempty := by
    by_contra hn
    apply done
    rw [G.reached_all root S]
    have respect : G.Respects G.edges (G.Reached root S) := by
      intro f hf
      by_contra h
      exact hn ⟨f,mem_filter.mpr ⟨hf,h⟩⟩
    exact fun x => (hg _ respect root x).mp .start
  obtain ⟨e,he,hmin⟩ := exists_min_image choices G.cost someChoice
  obtain ⟨eg,hne⟩ := mem_filter.mp he
  have hs : e ∉ S := fun h => hne (G.reached_respects root S e h)
  have hc : G.FromRoot root S e := ⟨eg,hne,fun f hf hn => hmin f (mem_filter.mpr ⟨hf,hn⟩)⟩
  exact prim_terminates root hg (insert_subset eg sub) (run.add hc)
termination_by G.edges.card - S.card
decreasing_by
  have h := card_le_card (insert_subset eg sub)
  rw [card_insert_of_notMem hs] at h ⊢
  omega


/-- The second objective rules out redundant zero-length edges. -/
def Best (T : Finset E) := G.Minimum T ∧ ∀ U, G.Minimum U → T.card ≤ U.card

def Promising (A : Finset E) := ∃ T, G.Best T ∧ A ⊆ T

theorem empty_promising (hg : G.Connected G.edges) : G.Promising ∅ := by
  obtain ⟨T,ht⟩ := G.exists_minimum hg
  let opts := G.edges.powerset.filter G.Minimum
  have ht' : T ∈ opts := mem_filter.mpr ⟨mem_powerset.mpr ht.1,ht⟩
  obtain ⟨U,hu,h⟩ := exists_min_image opts card ⟨T,ht'⟩
  exact ⟨U, ⟨(mem_filter.mp hu).2, fun W hw =>
    h W (mem_filter.mpr ⟨mem_powerset.mpr hw.1,hw⟩)⟩, empty_subset _⟩

theorem best_tree (nn : ∀ f ∈ G.edges, 0 ≤ G.cost f) (ht : G.Best T) :
    G.Tree T := by
  refine ⟨ht.1.2.1, fun f hf hc => ?_⟩
  apply (card_erase_lt_of_mem hf).not_ge
  refine ht.2 _ ⟨(erase_subset f _).trans ht.1.1, hc, fun U hu hconn => ?_⟩
  exact le_trans (sum_le_sum_of_subset_of_nonneg (erase_subset f T)
    (fun g hg _ => nn g (ht.1.1 hg))) (ht.1.2.2 _ hu hconn)

/-- Lemma 6.3.1. Find a minimal witness for the connection inside the
optimal extension. Exchange one of its crossing edges, even at equal cost. -/
theorem light_edge (hs : G.Promising S) (choice : G.Prim S e) :
    G.Promising (insert e S) := by
  obtain ⟨T,ht,st⟩ := hs
  obtain ⟨he,p,respect,hx,least⟩ := choice
  by_cases hne : e ∈ T
  · exact ⟨T,ht,insert_subset hne st⟩
  have h : G.Joins T e := fun q hq => ht.1.2.1 q hq _ _
  let family := T.powerset.filter (fun P => G.Joins P e)
  have heT : T ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h⟩
  obtain ⟨P,hP,minP⟩ := exists_min_image family card ⟨_,heT⟩
  have sub := mem_powerset.mp (mem_filter.mp hP).1
  have path := (mem_filter.mp hP).2
  have hp : ¬ G.Respects P p := fun hp => hx (path p hp)
  unfold Respects at hp
  push_neg at hp
  obtain ⟨f,hf,hxf⟩ := hp
  have hmin : ¬ G.Joins (P.erase f) e := fun hc =>
    (card_erase_lt_of_mem hf).not_ge (minP _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset f _).trans sub),hc⟩))
  have conn : G.Connected (insert e (T.erase f)) :=
    G.exchange ht.1.2.1 (fun q hq => G.pivot path hmin q (fun g hg =>
      hq g (insert_subset_insert e (erase_subset_erase f sub) hg)))
  have out : e ∉ T.erase f := fun he' => hne (mem_of_mem_erase he')
  refine ⟨insert e (T.erase f), ⟨⟨insert_subset he ((erase_subset f T).trans ht.1.1),
    conn, ?_⟩, ?_⟩, insert_subset_insert _ ?_⟩
  · intro U hu hc
    rw [sum_insert out]
    exact le_trans (add_le_add_right (least f (ht.1.1 (sub hf)) hxf) _)
      ((add_sum_erase T G.cost (sub hf)).le.trans (ht.1.2.2 U hu hc))
  · intro U hu
    rw [card_insert_of_notMem out, card_erase_add_one (sub hf)]
    exact ht.2 U hu
  · intro g hg
    exact mem_erase.mpr ⟨fun eq => hxf (respect f (eq ▸ hg)),st hg⟩

theorem completed {rule : Finset E → E → Prop}
    (good : ∀ {A e}, rule A e → G.Prim A e)
    (nn : ∀ f ∈ G.edges, 0 ≤ G.cost f)
    (hg : G.Connected G.edges) (run : Grow rule S) (done : G.Connected S) :
    G.Best S ∧ G.Tree S := by
  have h : G.Promising S := by
    clear done
    induction run with
    | start => exact G.empty_promising hg
    | add _ h ih => exact G.light_edge ih (good h)
  obtain ⟨T,ht,sub⟩ := h
  have tree := G.best_tree nn ht
  exact (G.eq_tree tree sub done).symm ▸ And.intro ht tree

/-- Theorem 6.3.2, including existence and arbitrary tie-breaking. -/
theorem kruskal (nn : ∀ f ∈ G.edges, 0 ≤ G.cost f) (hg : G.Connected G.edges) :
    (∃ S, Grow G.Kruskal S ∧ G.Connected S) ∧
    ∀ S, Grow G.Kruskal S → G.Connected S → G.Best S ∧ G.Tree S :=
  ⟨G.grow_terminates hg (empty_subset _) .start,
    fun _ => G.completed (fun h => G.kruskal_choice h) nn hg⟩

/-- Theorem 6.3.3, starting at an arbitrary root. -/
theorem prim (root : V) (nn : ∀ f ∈ G.edges, 0 ≤ G.cost f) (hg : G.Connected G.edges) :
    (∃ S, Grow (G.FromRoot root) S ∧ G.Connected S) ∧
    ∀ S, Grow (G.FromRoot root) S → G.Connected S → G.Best S ∧ G.Tree S :=
  ⟨G.prim_terminates root hg (empty_subset _) .start,
    fun _ => G.completed (fun h => G.rooted_safe root h) nn hg⟩

end Graph
end Fundamentals.Greedy.SpanningTree
