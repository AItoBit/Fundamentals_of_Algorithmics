import Mathlib.Tactic

/-! # Problem 6.6. Optimal change in a geometric coin system

The maximal denomination has unrestricted multiplicity. The lower
multiplicities are the low digits of the amount in base p. -/
namespace Fundamentals.RadixCoins

/-- Issue low digits and scale the larger coins in the recursive answer. -/
def greedy (p : ℕ) : ℕ → ℕ → List ℕ
  | 0, n => List.replicate n 1
  | k+1, n => List.replicate (n%p) 1 ++ (greedy p k (n/p)).map (p * ·)

theorem exact_payment (p k n : ℕ) : (greedy p k n).sum = n := by
  induction k generalizing n with
  | zero => simp [greedy]
  | succ k ih =>
    have eq (l : List ℕ) : (l.map (p * ·)).sum = p * l.sum := by
      simpa using List.sum_map_mul_left l id p
    rw [greedy,List.sum_append,List.sum_replicate,eq,ih]
    simpa using Nat.mod_add_div n p

def Legal (p k : ℕ) (l : List ℕ) := ∀ c ∈ l, ∃ j ≤ k, c = p^j

theorem legal (p k n : ℕ) : Legal p k (greedy p k n) := by
  induction k generalizing n with
  | zero =>
    intro c h
    exact ⟨0,le_rfl,by simpa using (List.mem_replicate.mp h).2⟩
  | succ k ih =>
    intro c h
    rw [greedy,List.mem_append] at h
    rcases h with one|large
    · exact ⟨0,Nat.zero_le _,by simpa using (List.mem_replicate.mp one).2⟩
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp large
    obtain ⟨j,hj,rfl⟩ := ih _ _ ha
    exact ⟨j+1,Nat.succ_le_succ hj,pow_succ' _ _ |>.symm⟩

/-- Adding a coin costs at most one unit in the normalized representation.
For a penny, the only nontrivial case is carrying into the next digit. -/
theorem add_coin {p : ℕ} (hp : 1 < p) (k n j : ℕ) (hj : j ≤ k) :
    (greedy p k (n+p^j)).length ≤ (greedy p k n).length + 1 := by
  induction k generalizing n j with
  | zero => have : j = 0 := by omega
            simp [greedy,this]
  | succ k ih =>
    have pos : 0 < p := by omega
    simp only [greedy,List.length_append,List.length_replicate,List.length_map]
    cases j with
    | succ j =>
      rw [pow_succ', Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ pos]
      have := ih (n/p) j (by omega)
      omega
    | zero =>
      rw [pow_zero]
      have e : n+1 = (n%p+1) + p*(n/p) := by have := Nat.mod_add_div n p; omega
      rw [e,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ pos]
      rcases lt_or_ge (n%p+1) p with h|h
      · rw [Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,zero_add]
        omega
      · have he : n%p + 1 = p := by have := Nat.mod_lt n pos; omega
        rw [he,Nat.mod_self,Nat.div_self pos,add_comm 1]
        have := ih (n/p) 0 (Nat.zero_le _)
        rw [pow_zero] at this
        omega

theorem optimal {p : ℕ} (hp : 1 < p) (k : ℕ) (xs : List ℕ) (h : Legal p k xs) :
    (greedy p k xs.sum).length ≤ xs.length := by
  induction xs with
  | nil =>
    suffices ∀ i, greedy p i 0 = [] by simp [this]
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [greedy,ih]
  | cons x xs ih =>
    obtain ⟨j,hj,rfl⟩ := h x List.mem_cons_self
    rw [List.sum_cons, Nat.add_comm, List.length_cons]
    exact (add_coin hp k _ j hj).trans (Nat.succ_le_succ
      (ih fun _ hc => h _ (List.mem_cons_of_mem _ hc)))

end Fundamentals.RadixCoins
