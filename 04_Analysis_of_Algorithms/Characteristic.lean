import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Data.Real.GoldenRatio
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Ring

/-! # §§4.7.2–4.7.3 Characteristic polynomials

For a normalized recurrence of order k the unknown term u(n+k) is on the left.
The operator E shifts a sequence one place. A polynomial P acts as P(E).
This formulation works over a field containing the roots, including ℂ.
-/

open Matrix Polynomial

namespace Algorithmics.Characteristic

variable {K : Type*} [Field K] (R : LinearRecurrence K)

/-- Equation 4.7. Superposition for homogeneous solutions. -/
theorem superpose {u v : ℕ → K} (hu : R.IsSolution u) (hv : R.IsSolution v) (a b : K) :
    R.IsSolution (fun n => a * u n + b * v n) :=
  R.solSpace.add_mem (R.solSpace.smul_mem a hu) (R.solSpace.smul_mem b hv)

/-- Geometric solutions and characteristic roots. -/
theorem root_iff (r : K) :
    (R.IsSolution fun n => r^n) ↔ R.charPoly.IsRoot r := R.geom_sol_iff_root_charPoly r

/-- Equation 4.8. For k distinct roots, fit the initial k values with a
Vandermonde system. The fitted solution agrees at every later index. -/
theorem distinct_roots {r : Fin R.order → K} (hi : Function.Injective r)
    (hr : ∀ i, R.charPoly.IsRoot (r i)) {u : ℕ → K} (hu : R.IsSolution u) :
    ∃ c : Fin R.order → K, ∀ n : ℕ, u n = ∑ i, c i * r i ^ n := by
  let v : Fin R.order → K := fun j => u j
  let c := v ᵥ* (vandermonde r)⁻¹
  have fit : c ᵥ* (vandermonde r) = v := by
    have hu' := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hi)
    exact (vecMul_vecMul _ _ _).trans (by rw [nonsing_inv_mul _ hu', vecMul_one])
  let w := ∑ i, c i • (fun n : ℕ => r i ^ n)
  have hw : R.IsSolution w := by
    apply R.solSpace.sum_mem
    intro i _
    exact R.solSpace.smul_mem _ ((root_iff R _).mpr (hr i))
  have eq : u = w := by
    apply (R.sol_eq_of_eq_init u w hu hw).mpr
    intro n hn
    let j : Fin R.order := ⟨n, Finset.mem_range.mp hn⟩
    simpa [w, v, j, vecMul, dotProduct, vandermonde_apply, Finset.sum_apply]
      using (congrFun fit j).symm
  exact ⟨c, fun n => by simpa [w, Finset.sum_apply] using congrFun eq n⟩

/-- Forward shift on sequences. -/
def shift : Module.End K (ℕ → K) where
  toFun u n := u (n+1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem shift_pow (u : ℕ → K) (m n : ℕ) :
    ((shift (K := K)) ^ m) u n = u (n+m) := by
  induction m generalizing u with
  | zero => rfl
  | succ m ih => rw [pow_succ, Module.End.mul_apply, ih]; rfl

/-- Evaluating the characteristic polynomial at E recovers the original
linear recurrence, with the right side moved to the left. -/
theorem operator_iff (u : ℕ → K) :
    R.IsSolution u ↔ aeval shift R.charPoly u = 0 := by
  rw [LinearRecurrence.charPoly, map_sub, map_sum, LinearMap.sub_apply, sub_eq_zero,
    funext_iff]
  unfold LinearRecurrence.IsSolution
  simp only [aeval_monomial, Module.End.mul_apply, LinearMap.sum_apply, Finset.sum_apply]
  change (∀ n, _) ↔ ∀ n, (1 : K) * (shift ^ R.order) u n =
    ∑ i : Fin R.order, R.coeffs i * (shift ^ (i : ℕ)) u n
  simp only [one_mul, shift_pow]

/-- Iteration of E − b on polynomial times exponential sequences. -/
theorem shift_difference (b : K) (F : K → K) (m n : ℕ) :
    aeval shift ((X - C b)^m) (fun i : ℕ => b^i * F i) n =
      b^(n+m) * ((fwdDiff 1)^[m] F) n := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', map_mul, Module.End.mul_apply, map_sub, aeval_X, aeval_C]
    change aeval shift ((X - C b)^m) (fun i : ℕ => b^i * F i) (n+1) -
      b * aeval shift ((X - C b)^m) (fun i : ℕ => b^i * F i) n = _
    rw [ih, ih, Function.iterate_succ_apply', fwdDiff, Nat.cast_succ,
      show n + 1 + m = n+m+1 by omega, Nat.add_assoc, ← Nat.add_assoc n m 1, pow_succ]
    ring

/-- Multiplicity m supplies the m solutions bⁿ, n bⁿ, …, n^(m−1) bⁿ. -/
theorem repeated_root {m j : ℕ} {b : K} (h : (X - C b)^m ∣ R.charPoly) (hj : j < m) :
    R.IsSolution (fun i : ℕ => b^i * (i : K)^j) := by
  obtain ⟨q, hq⟩ := h
  rw [operator_iff, hq, mul_comm, map_mul, Module.End.mul_apply]
  have hzero : aeval shift ((X - C b)^m) (fun i : ℕ => b^i * (i : K)^j) = 0 := by
    funext n
    rw [shift_difference b (fun x => x^j), fwdDiff_iter_pow_eq_zero_of_lt hj]
    simp
  rw [hzero, map_zero]

/-- §4.7.3. If P(E)u = bⁿQ(n), the extra characteristic factor
(X − b)^(deg Q + 1) removes the forcing term. This is a one-way implication. -/
theorem homogenize (P Q : K[X]) (b : K) (u : ℕ → K)
    (hu : aeval shift P u = fun n : ℕ => b^n * Q.eval (n : K)) :
    aeval shift (P * (X-C b)^(Q.natDegree+1)) u = 0 := by
  rw [mul_comm, map_mul, Module.End.mul_apply, hu]
  funext n
  rw [shift_difference b Q.eval, Q.fwdDiff_iter_degree_add_one_eq_zero]
  simp

end Algorithmics.Characteristic
