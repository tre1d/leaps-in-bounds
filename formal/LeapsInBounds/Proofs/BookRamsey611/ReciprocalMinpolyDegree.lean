module

public import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open Polynomial

private noncomputable def reciprocalLift (q : ℚ[X]) : ℚ[X] :=
  ∑ i ∈ q.support, C (q.coeff i) * X ^ (q.natDegree - i) * (X ^ 2 + 1) ^ i

private theorem reciprocalLift_monic_degree (q : ℚ[X]) (hq : q.Monic) :
    (reciprocalLift q).Monic ∧ (reciprocalLift q).natDegree = 2 * q.natDegree := by
  let term (i : ℕ) := C (q.coeff i) * X ^ (q.natDegree - i) * (X ^ 2 + 1) ^ i
  have hquad : (X ^ 2 + 1 : ℚ[X]).Monic := by
    simpa only [map_one] using (monic_X_pow_add_C (R := ℚ) 1 (n := 2) (by decide))
  have hquadDegree : (X ^ 2 + 1 : ℚ[X]).natDegree = 2 := by
    simpa only [map_one] using (natDegree_X_pow_add_C (R := ℚ) (n := 2) (r := 1))
  have hterm (i : ℕ) : (term i).natDegree ≤ q.natDegree - i + i * 2 := by
    calc
      (term i).natDegree ≤ (C (q.coeff i) * X ^ (q.natDegree - i)).natDegree +
          ((X ^ 2 + 1 : ℚ[X]) ^ i).natDegree := natDegree_mul_le
      _ ≤ _ := by
        rw [hquad.natDegree_pow, hquadDegree]
        exact Nat.add_le_add_right (natDegree_C_mul_X_pow_le _ _) _
  change (∑ i ∈ q.support, term i).Monic ∧
    (∑ i ∈ q.support, term i).natDegree = 2 * q.natDegree
  have hdegree : (∑ i ∈ q.support, term i).natDegree ≤ 2 * q.natDegree := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
    exact (hterm i).trans (by omega)
  have hcoeff : (∑ i ∈ q.support, term i).coeff (2 * q.natDegree) = 1 := by
    rw [finsetSum_coeff, Finset.sum_eq_single_of_mem _
      (natDegree_mem_support_of_ne_zero hq.ne_zero)]
    · have htop : term q.natDegree = (X ^ 2 + 1 : ℚ[X]) ^ q.natDegree := by
        simp [term, hq.coeff_natDegree]
      have htopDegree : ((X ^ 2 + 1 : ℚ[X]) ^ q.natDegree).natDegree = 2 * q.natDegree := by
        rw [hquad.natDegree_pow, hquadDegree, Nat.mul_comm]
      rw [htop, ← htopDegree]
      exact (hquad.pow q.natDegree).coeff_natDegree
    · intro i hi hne
      have := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
      exact coeff_eq_zero_of_natDegree_lt ((hterm i).trans_lt (by omega))
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hdegree hcoeff,
    natDegree_eq_of_le_of_coeff_ne_zero hdegree (hcoeff.symm ▸ one_ne_zero)⟩

private theorem aeval_reciprocalLift {K : Type*} [Field K] [Algebra ℚ K]
    {z : K} (hz : z ≠ 0) (q : ℚ[X]) :
    aeval z (reciprocalLift q) = z ^ q.natDegree * aeval (z + z⁻¹) q := by
  have hquad : z ^ 2 + 1 = z * (z + z⁻¹) := by
    rw [mul_add, mul_inv_cancel₀ hz, pow_two]
  rw [aeval_def (x := z + z⁻¹), eval₂_eq_sum, sum_def, Finset.mul_sum]
  simp only [reciprocalLift, map_sum, map_mul, map_pow, map_add, aeval_C, aeval_X, map_one]
  apply Finset.sum_congr rfl
  intro i hi
  have hindex := le_natDegree_of_ne_zero (mem_support_iff.mp hi)
  rw [hquad, mul_pow]
  calc
    _ = algebraMap ℚ K (q.coeff i) * (z ^ (q.natDegree - i) * z ^ i) *
        (z + z⁻¹) ^ i := by ring
    _ = _ := by rw [← pow_add, Nat.sub_add_cancel hindex]; ring

/-- Clearing the denominators in the minimal polynomial of `z + z⁻¹` gives a monic
annihilating polynomial for `z` with twice its degree. -/
theorem minpoly_natDegree_le_twice_reciprocal_sum {K : Type*} [Field K] [Algebra ℚ K]
    {z : K} (hz : z ≠ 0) (hSum : IsIntegral ℚ (z + z⁻¹)) :
    (minpoly ℚ z).natDegree ≤ 2 * (minpoly ℚ (z + z⁻¹)).natDegree := by
  let q := minpoly ℚ (z + z⁻¹)
  obtain ⟨hmonic, hdegree⟩ := reciprocalLift_monic_degree q (minpoly.monic hSum)
  have hroot : aeval z (reciprocalLift q) = 0 := by
    rw [aeval_reciprocalLift hz, show aeval (z + z⁻¹) q = 0 from minpoly.aeval _ _, mul_zero]
  rw [← hdegree]
  exact natDegree_le_of_dvd (minpoly.dvd ℚ z hroot) hmonic.ne_zero

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.minpoly_natDegree_le_twice_reciprocal_sum
