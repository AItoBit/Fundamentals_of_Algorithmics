import Mathlib.Tactic

/-! # §§6.1–6.2. Greedy change with unlimited multiplicities

A denomination list is supplied in descending order. The returned list is
the coins handed out, followed by a separate unpaid balance. -/
namespace Fundamentals.Coins

def pay : List Nat → Nat → List Nat × Nat
  | [], n => ([], n)
  | d :: ds, n =>
    let rest := pay ds (n % d)
    (List.replicate (n / d) d ++ rest.1, rest.2)

theorem balance (ds : List Nat) (n : Nat) :
    (pay ds n).1.sum + (pay ds n).2 = n := by
  induction ds generalizing n with
  | nil => simp [pay]
  | cons d ds ih =>
    simp only [pay, List.sum_append, List.sum_replicate, smul_eq_mul, Nat.add_assoc, ih]
    exact Nat.div_add_mod' n d

def us := [100, 25, 10, 5, 1]

theorem exact_us (n : Nat) : (pay us n).1.sum = n := by
  have h := balance us n
  have hz : (pay us n).2 = 0 := by simp [us, pay, Nat.mod_one]
  rwa [hz, Nat.add_zero] at h

theorem legal (ds : List Nat) (n : Nat) : (pay ds n).1 ⊆ ds := by
  induction ds generalizing n with
  | nil => exact List.Subset.refl _
  | cons d ds ih =>
    intro c hc
    simp only [pay, List.mem_append] at hc
    rcases hc with h | h
    · exact List.mem_cons.mpr (.inl (List.mem_replicate.mp h).2)
    · exact List.mem_cons_of_mem _ (ih _ h)

def count (n : Nat) := n / 100 + n % 100 / 25 + n % 25 / 10 +
  n % 25 % 10 / 5 + n % 5

theorem pay_count (n : Nat) : (pay us n).1.length = count n := by
  simp [us, pay, count]
  omega

/-- Adding a coin can increase the greedy count by at most one.
Periodicity removes the unbounded quotient before checking the hundred residues. -/
theorem one_coin (n c : Nat) (hc : c ∈ us) : count (c+n) ≤ count n + 1 := by
  have period (q r : Nat) : count (r + 100*q) = count r + q := by
    unfold count
    omega
  have small : ∀ r : Fin 100, ∀ x ∈ us, count (x+r.val) ≤ count r.val + 1 := by
    unfold us
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    decide
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 100 ∧ n = r + 100*q :=
    ⟨n/100, n%100, Nat.mod_lt _ (by decide), (Nat.mod_add_div n 100).symm⟩
  rw [← Nat.add_assoc, period, period]
  have h : count (c+r) ≤ count r + 1 := small ⟨r, hr⟩ c hc
  omega

theorem optimal (n : Nat) (other : List Nat) (allowed : other ⊆ us) (paid : other.sum = n) :
    (pay us n).1.length ≤ other.length := by
  subst n
  rw [pay_count]
  induction other with
  | nil => decide
  | cons c cs ih =>
    rw [List.sum_cons, List.length_cons]
    exact (one_coin _ c (allowed List.mem_cons_self)).trans
      (Nat.succ_le_succ (ih (fun _ h => allowed (List.mem_cons_of_mem _ h))))

theorem example289 : (pay us 289).1 = [100,100,25,25,25,10,1,1,1,1] := by decide

/-- A shorter, legal exact payment refutes optimality. -/
def Counter (ds : List Nat) (n : Nat) (alt : List Nat) : Prop :=
  (pay ds n).2 = 0 ∧ alt ⊆ ds ∧ alt.sum = n ∧ alt.length < (pay ds n).1.length

theorem old_pence : Counter [30,24,12,6,3,1] 48 [24,24] := by unfold Counter; decide
-- Half-escudo units, integer price 40 escudos (Problem 6.3).
theorem escudos : Counter [100,50,40,20,10,5,2] 80 [40,40] := by unfold Counter; decide
theorem no_nickels : Counter [100,25,10,1] 30 [10,10,10] := by unfold Counter; decide
theorem doubling_not_enough : Counter [9,4,1] 12 [4,4,4] := by unfold Counter; decide

end Fundamentals.Coins
