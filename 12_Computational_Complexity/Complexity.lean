-- Adapted from AItoBit/algorithm-desing-kleinberg, 08_NP_and_Computational_Intractability/Classes.lean
-- (Apache-2.0, revision 28b6b7b1). See the chapter guide for changes.
import Mathlib.Tactic

/-! # §§12.5–12.6. Oracle reductions and polynomial certificates

The abstract machine supplies its polynomial-time predicates together
with the standard operational closure laws: inline a polynomial decider,
compose polynomial oracle machines, ignore a certificate and negate an
answer. A reduction can make adaptive calls. Its meaning here is Cook
reducibility. Many-one maps form a special case. Complexity statements
below are uniform in the machine. The circuit compilation assumptions are
isolated in Compiler. In particular, cook_levin is a conditional statement
about circuits, not an unconditional proof of Theorem 12.5.15.
-/

namespace Fundamentals.Complexity

abbrev Word := List Bool
abbrev Language := Word → Bool
abbrev Verifier := Word → Word → Bool

def complement (X : Language) : Language := fun x => !(X x)

structure Model where
  fast : Language → Prop
  verifies : Verifier → Prop
  oracle : (Language → Language) → Prop
  mapping : (Word → Word) → Prop
  identity : oracle id
  substitute : ∀ F G, oracle F → oracle G → oracle (fun X => F (G X))
  simulate : ∀ F X, oracle F → fast X → fast (F X)
  oneQuery : ∀ f, mapping f → oracle (fun X x => X (f x))
  ignore : ∀ X, fast X → verifies (fun x _ => X x)
  negate : ∀ X, fast X → fast (complement X)

variable {M : Model} {X Y Z : Language}

/-- The oracle program may query its black box more than once. -/
def Reduces (M : Model) (Y X : Language) := ∃ F, M.oracle F ∧ F X = Y

def ManyOne (M : Model) (Y X : Language) := ∃ f, M.mapping f ∧ ∀ x, Y x = X (f x)

/-- Theorem 12.5.8. A single query suffices for a many-one reduction. -/
theorem ManyOne.cook (h : ManyOne M Y X) : Reduces M Y X := by
  obtain ⟨f,hf,eq⟩ := h
  exact ⟨_, M.oneQuery f hf, funext fun x => (eq x).symm⟩

theorem reflexive (M : Model) (X : Language) : Reduces M X X := ⟨_,M.identity,rfl⟩

/-- Theorem 12.5.6. Supply the target decider to the oracle program. -/
theorem Reduces.solve (h : Reduces M Y X) (p : M.fast X) : M.fast Y := by
  obtain ⟨F,hF,rfl⟩ := h
  exact M.simulate F X hF p

theorem Reduces.hard (h : Reduces M Y X) (hy : ¬ M.fast Y) : ¬ M.fast X :=
  fun hx => hy (h.solve hx)

theorem Reduces.trans (h : Reduces M Z Y) (g : Reduces M Y X) : Reduces M Z X := by
  obtain ⟨F,hF,rfl⟩ := h
  obtain ⟨G,hG,rfl⟩ := g
  exact ⟨_,M.substitute F G hF hG, rfl⟩

/-- Nonnegative integer polynomials in the instance size. -/
inductive Bound where
  | size
  | const (k : ℕ)
  | add (p q : Bound)
  | mul (p q : Bound)

def Bound.eval : Bound → ℕ → ℕ
  | .size, n => n
  | .const k, _ => k
  | .add p q, n => p.eval n + q.eval n
  | .mul p q, n => p.eval n * q.eval n

def Yes (B : Verifier) (p : Bound) (x : Word) : Prop :=
  ∃ t, t.length ≤ p.eval x.length ∧ B x t = true

def P (M : Model) : Set Language := {X | M.fast X}

def NP (M : Model) : Set Language :=
  {X | ∃ B p, M.verifies B ∧ ∀ x, X x = true ↔ Yes B p x}

def coNP (M : Model) : Set Language := {X | complement X ∈ NP M}

def Complete (M : Model) (X : Language) : Prop :=
  X ∈ NP M ∧ ∀ Y ∈ NP M, Reduces M Y X

/-- Theorem 12.5.3. The empty string is enough for any efficient decider. -/
theorem p_in_np (M : Model) : P M ⊆ NP M := by
  intro X hx
  refine ⟨_, .const 0, M.ignore X hx, fun x => ?_⟩
  exact ⟨fun h => ⟨[],le_rfl,h⟩, fun ⟨_,_,h⟩ => h⟩

/-- Open questions, represented as propositions. -/
def PEqualsNP (M : Model) : Prop := P M = NP M
def NPEqualsCoNP (M : Model) : Prop := NP M = coNP M
def GoodCharacterizationQuestion (M : Model) : Prop := P M = NP M ∩ coNP M

theorem complete_iff (hx : Complete M X) : X ∈ P M ↔ PEqualsNP M := by
  constructor
  · intro fast
    exact Set.Subset.antisymm (p_in_np M) (fun Y hy => (hx.2 Y hy).solve fast)
  · intro eq
    rw [show P M = NP M from eq]
    exact hx.1

/-- A topologically ordered circuit can use the inputs and earlier gates
by index. The latest computed gate has index zero. -/
inductive Gate where
  | fixed (b : Bool)
  | neg (i : ℕ)
  | conj (i j : ℕ)
  | disj (i j : ℕ)

def Gate.run (w : Word) : Gate → Bool
  | .fixed b => b
  | .neg i => !w[i]?.getD false
  | .conj i j => w[i]?.getD false && w[j]?.getD false
  | .disj i j => w[i]?.getD false || w[j]?.getD false

structure Circuit where
  arity : ℕ
  gates : List Gate

def Circuit.eval (C : Circuit) (w : Word) : Bool :=
  ((C.gates.foldl (fun acc g => Gate.run acc g :: acc) w).head?).getD false

abbrev Decoder := Word → Option Circuit

def circuitCheck (decode : Decoder) (x t : Word) : Bool :=
  match decode x with
  | none => false
  | some C => decide (t.length = C.arity) && C.eval t

noncomputable def circuitSAT (decode : Decoder) (x : Word) : Bool := by
  classical
  exact decide (∃ t, circuitCheck decode x t = true)

theorem sat_iff (decode : Decoder) (x : Word) :
    circuitSAT decode x = true ↔ ∃ t, circuitCheck decode x t = true := by
  classical
  simp [circuitSAT]

/-- An explicit wire encoding has polynomial input arity and a polynomial
evaluator. The machine-to-circuit simulation compiles each fixed verifier
on a fixed instance, with existentially quantified input bits representing
a padded certificate. The circuit can try all feasible lengths. -/
structure Compiler (M : Model) (decode : Decoder) where
  efficient : M.verifies (circuitCheck decode)
  size : Bound
  arity : ∀ x C, decode x = some C → C.arity ≤ size.eval x.length
  build : Verifier → Bound → Word → Word
  uniform : ∀ B p, M.verifies B → M.mapping (build B p)
  simulate : ∀ B p, M.verifies B → ∀ x, ∃ C, decode (build B p x) = some C ∧
    ∀ w, w.length = C.arity → (C.eval w = true ↔
      ∃ t, t.length ≤ p.eval x.length ∧ B x t = true ∧ w = t ++ List.replicate (C.arity - t.length) false)
  room : ∀ B p x C, decode (build B p x) = some C → p.eval x.length ≤ C.arity

/-- Conditional on uniform circuit simulation, derive both certification
and a many-one reduction for every NP language. -/
theorem cook_levin {decode : Decoder} (compiler : Compiler M decode) :
    Complete M (circuitSAT decode) := by
  constructor
  · refine ⟨_, compiler.size, compiler.efficient, fun x => ?_⟩
    rw [sat_iff]
    constructor
    · rintro ⟨t,ht⟩
      refine ⟨t,?_,ht⟩
      cases h : decode x with
      | none => simp [circuitCheck,h] at ht
      | some C =>
        simp [circuitCheck,h] at ht
        exact ht.1.trans_le (compiler.arity x C h)
    · exact fun ⟨t,_,ht⟩ => ⟨t,ht⟩
  · rintro Y ⟨B,p,hB,spec⟩
    apply ManyOne.cook
    refine ⟨_,compiler.uniform B p hB, fun x => Bool.eq_iff_iff.mpr ?_⟩
    obtain ⟨C,hC,sim⟩ := compiler.simulate B p hB x
    rw [spec x, sat_iff]
    constructor
    · rintro ⟨t,len,good⟩
      have hl := len.trans (compiler.room B p x C hC)
      let w := t ++ List.replicate (C.arity - t.length) false
      have hw : w.length = C.arity := by simp [w]; omega
      refine ⟨w, ?_⟩
      simp only [circuitCheck, hC, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw,(sim w hw).mpr ⟨t,len,good,rfl⟩⟩
    · rintro ⟨w,hw⟩
      simp [circuitCheck,hC] at hw
      obtain ⟨t,len,good,_⟩ := (sim w hw.1).mp hw.2
      exact ⟨t,len,good⟩

/-- Theorem 12.5.11. The book uses polynomial Turing reductions. -/
theorem transfer (hy : Complete M Y) (hx : X ∈ NP M) (r : Reduces M Y X) : Complete M X :=
  ⟨hx,fun Z hz => (hy.2 Z hz).trans r⟩

theorem complement_iff : complement X ∈ P M ↔ X ∈ P M := by
  constructor
  · intro h
    have e : complement (complement X) = X := by ext x; simp [complement]
    exact e ▸ (show complement (complement X) ∈ P M from M.negate _ h)
  · exact M.negate _

theorem p_in_both (M : Model) : P M ⊆ NP M ∩ coNP M :=
  fun _ hx => ⟨p_in_np M hx, p_in_np M (complement_iff.mpr hx)⟩

theorem separation (ne : ¬ NPEqualsCoNP M) : ¬ PEqualsNP M := by
  intro eq
  apply ne
  ext X
  change X ∈ NP M ↔ complement X ∈ NP M
  rw [← show P M = NP M from eq, complement_iff]

/-- Non-deterministic choices form a computation tree with binary branches.
An accepting node may stop early. The fuel bounds the number of choices. -/
def branch (B : Verifier) (x : Word) : ℕ → Word → Bool
  | 0, w => B x w
  | n+1, w => B x w || branch B x n (false::w) || branch B x n (true::w)

theorem branch_spec (B : Verifier) (x : Word) (n : ℕ) (w : Word) :
    branch B x n w = true ↔ ∃ u : Word, u.length ≤ n ∧ B x (u ++ w) = true := by
  induction n generalizing w with
  | zero => simp [branch]
  | succ n ih =>
    rw [branch, Bool.or_eq_true, Bool.or_eq_true, ih, ih]
    constructor
    · rintro ((h | ⟨u,hu,h⟩) | ⟨u,hu,h⟩)
      · exact ⟨[], Nat.zero_le _, h⟩
      · exact ⟨u ++ [false], by simp [hu], by simpa using h⟩
      · exact ⟨u ++ [true], by simp [hu], by simpa using h⟩
    · rintro ⟨u,hu,h⟩
      cases u using List.reverseRecOn with
      | nil => exact .inl (.inl h)
      | append_singleton u b =>
        simp only [List.length_append, List.length_singleton, Nat.add_le_add_iff_right] at hu
        simp only [List.append_assoc, List.singleton_append] at h
        cases b
        · exact .inl (.inr ⟨u,hu,h⟩)
        · exact .inr ⟨u,hu,h⟩

theorem nondeterminism (M : Model) (X : Language) :
    X ∈ NP M ↔ ∃ B p, M.verifies B ∧
      ∀ x : Word, X x = true ↔ branch B x (Bound.eval p x.length) [] = true := by
  simp only [NP, Set.mem_setOf, Yes, branch_spec, List.append_nil]

/-- At each input the verifier reads a fixed polynomial number of fair bits.
Every outcome has a corresponding word. The tape convention also covers zero bits. -/
def yesCount (B : Verifier) (p : Bound) (x : Word) : ℕ :=
  (Finset.univ.filter (fun t : Fin (p.eval x.length) → Bool => B x (List.ofFn t))).card

def outcomes (p : Bound) (x : Word) : ℕ := 2 ^ (p.eval x.length)

/-- Bounded-error criteria using a 3/4 success threshold. -/
def BPP (M : Model) : Set Language :=
  {X | ∃ B p, M.verifies B ∧ ∀ x,
    (X x = true → 3 * outcomes p x ≤ 4 * yesCount B p x) ∧
    (X x = false → 4 * yesCount B p x ≤ outcomes p x)}

def RP (M : Model) : Set Language :=
  {X | ∃ B p, M.verifies B ∧ ∀ x,
    (X x = true → 3 * outcomes p x ≤ 4 * yesCount B p x) ∧
    (X x = false → yesCount B p x = 0)}

theorem p_in_rp (M : Model) : P M ⊆ RP M := by
  intro X hx
  refine ⟨_, .const 0, M.ignore X hx, fun x => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
    simp [yesCount, outcomes, Bound.eval, h]

theorem rp_in_bpp (M : Model) : RP M ⊆ BPP M := by
  rintro X ⟨B,p,hB,h⟩
  exact ⟨B,p,hB,fun x => ⟨(h x).1,fun e => by simp [(h x).2 e]⟩⟩

/-- Problem 12.64. An accepting random tape is a polynomial certificate.
For soundness the verifier must require the exact tape length. -/
theorem rp_in_np (checkLength : ∀ (B : Verifier) (p : Bound), M.verifies B →
    M.verifies (fun x w => decide (w.length = p.eval x.length) && B x w)) :
    RP M ⊆ NP M := by
  rintro X ⟨B,p,hB,h⟩
  refine ⟨_, p,checkLength B p hB, fun x => ?_⟩
  constructor
  · intro hx
    have hc : 0 < yesCount B p x := by
      have hp : 0 < outcomes p x := by unfold outcomes; positivity
      have := (h x).1 hx
      omega
    obtain ⟨t,ht⟩ := Finset.card_pos.mp hc
    exact ⟨List.ofFn t, by simp, by simp [(Finset.mem_filter.mp ht).2]⟩
  · rintro ⟨w,_,hw⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
    by_contra! hno
    have hz := (h x).2 (Bool.eq_false_iff.mpr hno)
    have ht : ∃ t : Fin (p.eval x.length) → Bool, List.ofFn t = w := by
      rw [← hw.1]
      exact ⟨w.get, List.ofFn_get _⟩
    obtain ⟨t,ht⟩ := ht
    have hp : 0 < yesCount B p x :=
      Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht.symm ▸ hw.2⟩⟩
    omega

end Fundamentals.Complexity



