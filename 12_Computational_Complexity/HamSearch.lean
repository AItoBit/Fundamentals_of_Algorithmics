import Std

/-! Chapter 12, §12.5.2, Theorem 12.5.5. Two oracle reductions between
Hamiltonian search and decision on undirected graphs. A vertex list has a
distinguished start followed by distinct remaining vertices. For a simple
cycle we require at least three vertices. Graphs are edge lists, with an
unordered edge represented by its endpoints in increasing order.

The search algorithm returns an actual ordering of the remaining vertices.
Its trace records every graph passed to the decision oracle. -/

namespace Algorithmics.HamSearch

abbrev Edge := Nat × Nat
abbrev Graph := List Edge

def edge (a b : Nat) : Edge := (min a b, max a b)

theorem edge_eq (a b x y : Nat) :
    edge a b = edge x y ↔ (a=x ∧ b=y) ∨ (a=y ∧ b=x) := by
  simp only [edge, Prod.mk.injEq]
  omega

theorem edge_symm (a b : Nat) : edge a b = edge b a :=
  (edge_eq _ _ _ _).mpr (.inr ⟨rfl,rfl⟩)

/-- Edges leading from p through xs to t, including the final edge to t. -/
def chain (p : Nat) : List Nat → Nat → Graph
  | [], t => [edge p t]
  | x::xs, t => edge p x :: chain x xs t

theorem chain_snoc (p t x : Nat) (xs : List Nat) :
    chain p (xs ++ [x]) t = chain p xs x ++ [edge x t] := by
  induction xs generalizing p with
  | nil => rfl
  | cons y ys ih => simp [chain, ih]

theorem chain_reverse (p t : Nat) (xs : List Nat) (e : Edge) :
    e ∈ chain t xs.reverse p ↔ e ∈ chain p xs t := by
  induction xs generalizing p with
  | nil => simp [chain, edge_symm t p]
  | cons x xs ih =>
    rw [List.reverse_cons, chain_snoc, List.mem_append, ih x, chain, List.mem_singleton,
      List.mem_cons, edge_symm x p, or_comm]

/-- At a vertex not internal to the walk, only a first or last edge can
be incident. This also covers a cycle whose start and end coincide. -/
theorem incident {p t x y : Nat} {xs : List Nat} (hx : x ∉ xs)
    (he : edge x y ∈ chain p xs t) :
    (x = p ∧ y = xs.headD t) ∨ (x = t ∧ y = xs.reverse.headD p) := by
  induction xs generalizing p with
  | nil => simpa [chain, edge_eq, List.headD] using he
  | cons a xs ih =>
    obtain ⟨hne,hx'⟩ := not_or.mp (mt List.mem_cons.mpr hx)
    rcases List.mem_cons.mp he with h | h
    · rcases (edge_eq _ _ _ _).mp h with h | h
      · exact .inl h
      · exact False.elim (hne h.1)
    · rcases ih hx' h with h | ⟨ht,hy⟩
      · exact False.elim (hne h.1)
      · refine .inr ⟨ht, ?_⟩
        rw [hy, List.reverse_cons]
        cases xs.reverse <;> rfl

structure Vertices where
  start : Nat
  rest : List Nat
  distinct : (start::rest).Nodup
  size : 2 ≤ rest.length

def Cycle (v : Vertices) (G : Graph) (xs : List Nat) :=
  xs.Perm v.rest ∧ chain v.start xs v.start ⊆ G

def Hamiltonian (v : Vertices) (G : Graph) := ∃ xs, Cycle v G xs

def DecisionOracle (v : Vertices) (D : Graph → Bool) :=
  ∀ G, D G = true ↔ Hamiltonian v G

/-- A search oracle is unconstrained on negative instances. -/
def SearchOracle (v : Vertices) (S : Graph → List Nat) :=
  ∀ G, Hamiltonian v G → Cycle v G (S G)

/-- HAMD from HAM. Check a single proposed witness. -/
def decideVia (v : Vertices) (S : Graph → List Nat) (G : Graph) :=
  let xs := S G
  decide (xs.Perm v.rest ∧ chain v.start xs v.start ⊆ G)

theorem decideVia_correct {v : Vertices} {S : Graph → List Nat} (h : SearchOracle v S) :
    DecisionOracle v (decideVia v S) := by
  intro G
  simp only [decideVia, decide_eq_true_eq]
  exact ⟨fun hc => ⟨S G,hc⟩, h G⟩

/-! HAM from HAMD, first stage. Drop each edge whenever the current
graph without it is still Hamiltonian. -/

def dropEdge (G : Graph) (e : Edge) := G.filter (· != e)

theorem mem_drop (G : Graph) (e f : Edge) : f ∈ dropEdge G e ↔ f ∈ G ∧ f ≠ e := by
  simp [dropEdge]

def prune (D : Graph → Bool) : List Edge → Graph → Graph × List Graph
  | [], G => (G,[])
  | e::es, G =>
    let q := dropEdge G e
    let r := prune D es (if D q then q else G)
    (r.1, q :: r.2)

theorem prune_cost (D : Graph → Bool) (es : List Edge) (G : Graph) :
    (prune D es G).2.length = es.length ∧
    ∀ q ∈ (prune D es G).2, q.length ≤ G.length := by
  induction es generalizing G with
  | nil => simp [prune]
  | cons e es ih =>
    let g := if D (dropEdge G e) then dropEdge G e else G
    have hg : (dropEdge G e).length ≤ G.length := List.length_filter_le _ _
    have hl : g.length ≤ G.length := by unfold g; split <;> omega
    obtain ⟨ha,hb⟩ := ih g
    refine ⟨congrArg Nat.succ ha, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hg
    · exact Nat.le_trans (hb q hq) hl

/-- Every cycle of the remaining graph must use all retained edges that
have already had a deletion trial. -/
theorem prune_correct {v : Vertices} {D : Graph → Bool} (hd : DecisionOracle v D)
    (es : List Edge) (G : Graph) (hG : Hamiltonian v G) :
    let H := (prune D es G).1
    H ⊆ G ∧ Hamiltonian v H ∧
      ∀ xs, Cycle v H xs → ∀ e ∈ es, e ∈ H → e ∈ chain v.start xs v.start := by
  induction es generalizing G with
  | nil => exact ⟨fun _ h => h,hG,by simp⟩
  | cons e es ih =>
    let g := if D (dropEdge G e) then dropEdge G e else G
    have hg : Hamiltonian v g := by
      unfold g
      split
      · exact (hd _).mp (by assumption)
      · exact hG
    have hsub : g ⊆ G := by
      unfold g
      split
      · exact fun f hf => ((mem_drop _ _ f).mp hf).1
      · exact fun _ h => h
    obtain ⟨h₁,h₂,h₃⟩ := ih g hg
    refine ⟨fun _ h => hsub (h₁ h), h₂, ?_⟩
    intro xs hx f hf hm
    rcases List.mem_cons.mp hf with rfl | hf
    · by_cases h : f ∈ chain v.start xs v.start
      · exact h
      have hy : Hamiltonian v (dropEdge G f) := by
        refine ⟨xs,hx.1,?_⟩
        intro a ha
        refine (mem_drop _ _ _).mpr ⟨hsub (h₁ (hx.2 ha)),?_⟩
        intro he
        exact h (he ▸ ha)
      have hkeep := h₁ hm
      unfold g at hkeep
      rw [if_pos ((hd _).mpr hy)] at hkeep
      exact False.elim (((mem_drop _ _ _).mp hkeep).2 rfl)
    · exact h₃ xs hx f hf hm

/-! Second stage. Starting at the distinguished vertex, repeatedly choose
the first as-yet-unvisited neighbor in the fixed vertex order. -/

def next (G : Graph) (p : Nat) (todo : List Nat) :=
  todo.find? (fun y => decide (edge p y ∈ G))

def follow (G : Graph) : Nat → Nat → List Nat → List Nat
  | 0, _, _ => []
  | n+1, p, todo =>
    match next G p todo with
    | none => []
    | some x => x :: follow G n x (todo.erase x)

def ExactOn (G : Graph) (p t : Nat) (xs : List Nat) :=
  ∀ a ∈ p::xs, ∀ b ∈ xs, edge a b ∈ G ↔ edge a b ∈ chain p xs t

theorem suffix_exact {G : Graph} {p t x : Nat} {xs : List Nat}
    (hp : p ∉ x::xs) (h : ExactOn G p t (x::xs)) : ExactOn G x t xs := by
  intro a ha b hb
  rw [h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb), chain, List.mem_cons]
  have h₁ : a ≠ p := fun e => hp (e ▸ ha)
  have h₂ : b ≠ p := fun e => hp (List.mem_cons_of_mem _ (e ▸ hb))
  exact or_iff_right (by rw [edge_eq]; omega)

theorem next_exists {G : Graph} {p t x : Nat} {xs todo : List Nat}
    (h : ExactOn G p t (x::xs)) (hp : (x::xs).Perm todo) :
    ∃ y, next G p todo = some y ∧ y ∈ x::xs ∧ edge p y ∈ chain p (x::xs) t := by
  cases he : next G p todo with
  | none =>
    have hx : edge p x ∈ G := (h p (by simp) x (by simp)).mpr (by simp [chain])
    exact False.elim (List.find?_eq_none.mp he x (hp.mem_iff.mp (by simp))
      (decide_eq_true hx))
  | some y =>
    have hy := hp.mem_iff.mpr (List.mem_of_find?_eq_some he)
    exact ⟨y,rfl,hy,(h p (by simp) y hy).mp (of_decide_eq_true (List.find?_some (p := fun z => decide (edge p z ∈ G)) he))⟩

theorem follow_path {G : Graph} {p t : Nat} {xs todo : List Nat}
    (hd : (p::xs).Nodup) (ht : t ∉ p::xs) (hp : xs.Perm todo)
    (h : ExactOn G p t xs) : follow G xs.length p todo = xs := by
  induction xs generalizing p todo with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hn,hd'⟩ := List.nodup_cons.mp hd
    obtain ⟨y,hy,_,he⟩ := next_exists h hp
    have hyx : y = x := by
      rcases incident hn he with h₁ | h₂
      · exact h₁.2
      · exact False.elim (ht (by simp [h₂.1]))
    subst y
    have hperm := hp.erase x
    rw [List.erase_cons_head] at hperm
    rw [List.length_cons,follow,hy]
    exact congrArg (x :: ·) (ih hd' (fun _h => ht (List.mem_cons_of_mem _ _h)) hperm (suffix_exact hn h))

theorem follow_first {G : Graph} {p x : Nat} {xs todo : List Nat}
    (hd : (p::x::xs).Nodup) (hp : (x::xs).Perm todo) (h : ExactOn G p p (x::xs))
    (hf : next G p todo = some x) : follow G todo.length p todo = x::xs := by
  obtain ⟨hn,hd'⟩ := List.nodup_cons.mp hd
  have hperm := hp.erase x
  rw [List.erase_cons_head] at hperm
  rw [← hp.length_eq, List.length_cons,follow,hf]
  exact congrArg (x :: ·) (follow_path hd' hn hperm (suffix_exact hn h))

theorem follow_cycle {v : Vertices} {G : Graph} {xs : List Nat}
    (hc : Cycle v G xs) (hex : G ⊆ chain v.start xs v.start) :
    Cycle v G (follow G v.rest.length v.start v.rest) := by
  have hlen := hc.1.length_eq
  have hsize := v.size
  cases xs with
  | nil => simp at hlen; omega
  | cons x xs =>
    have hd := (hc.1.symm.cons v.start).nodup v.distinct
    have h : ExactOn G v.start v.start (x::xs) := fun _ _ _ _ => ⟨fun he => hex he,
      fun he => hc.2 he⟩
    obtain ⟨y,hy,_,he⟩ := next_exists h hc.1
    rcases incident (List.nodup_cons.mp hd).1 he with h₁ | h₂
    · have hxy : y = x := h₁.2
      subst y
      rw [follow_first hd hc.1 h hy]
      exact hc
    · have hp := (List.reverse_perm (x::xs)).trans hc.1
      have hd' := (hp.symm.cons v.start).nodup v.distinct
      have hall (e : Edge) : e ∈ G ↔ e ∈ chain v.start (x::xs).reverse v.start :=
        Iff.trans ⟨fun h => hex h, fun h => hc.2 h⟩ (chain_reverse _ _ _ _).symm
      have hy' := h₂.2
      cases hrev : (x::xs).reverse with
      | nil =>
        have := congrArg List.length hrev
        simp at this
      | cons z zs =>
        rw [hrev] at hp hd' hall hy'
        have hyz : y = z := hy'
        subst y
        rw [follow_first hd' hp (fun _ _ _ _ => hall _) hy]
        exact ⟨hp, fun _ h => (hall _).mpr h⟩

/-- Return a vertex sequence, together with the oracle query trace.
The starting vertex and the closing return to it are implicit. -/
def search (v : Vertices) (D : Graph → Bool) (G : Graph) : Option (List Nat) × List Graph :=
  if D G then
    let r := prune D G G
    (some (follow r.1 v.rest.length v.start v.rest), G :: r.2)
  else (none,[G])

theorem search_cost (v : Vertices) (D : Graph → Bool) (G : Graph) :
    (search v D G).2.length = (if D G then G.length+1 else 1) ∧
    ∀ q ∈ (search v D G).2, q.length ≤ G.length := by
  obtain ⟨ha,hb⟩ := prune_cost D G G
  unfold search
  split
  · refine ⟨congrArg Nat.succ ha, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact Nat.le_refl _
    · exact hb q hq
  · simp

theorem search_correct {v : Vertices} {D : Graph → Bool} (hd : DecisionOracle v D)
    (G : Graph) :
    ((search v D G).1 = none ↔ ¬Hamiltonian v G) ∧
    ∀ xs, (search v D G).1 = some xs → Cycle v G xs := by
  rw [← hd G]
  unfold search
  split
  · rename_i h
    obtain ⟨hsub,⟨ys,hy⟩,hmin⟩ := prune_correct hd G G ((hd G).mp h)
    have hcover : (prune D G G).1 ⊆ chain v.start ys v.start :=
      fun e he => hmin ys hy e (hsub he) he
    have hf := follow_cycle hy hcover
    refine ⟨by simp [h],?_⟩
    intro xs he
    cases he
    exact ⟨hf.1, fun _ h => hsub (hf.2 h)⟩
  · rename_i h
    simp [h]

/-- Theorem 12.5.5. Search from a decision oracle takes exactly one
initial call and, on a positive instance, one call per original edge.
Decision from a search oracle checks the returned sequence once. -/
theorem ham_equivalence (v : Vertices) :
    (∀ S, SearchOracle v S → DecisionOracle v (decideVia v S)) ∧
    (∀ D, DecisionOracle v D →
      SearchOracle v (fun G => (search v D G).1.getD []) ∧
      ∀ G, (search v D G).2.length ≤ G.length + 1 ∧
        ∀ q ∈ (search v D G).2, q.length ≤ G.length) := by
  refine ⟨fun _ h => decideVia_correct h, ?_⟩
  intro D hd
  constructor
  · intro G hg
    change Cycle v G ((search v D G).1.getD [])
    obtain ⟨hn,hc⟩ := search_correct hd G
    cases he : (search v D G).1 with
    | none => exact False.elim ((hn.mp he) hg)
    | some xs => exact hc xs he
  · intro G
    obtain ⟨ha,hb⟩ := search_cost v D G
    exact ⟨by rw [ha]; split <;> omega, hb⟩

end Algorithmics.HamSearch
