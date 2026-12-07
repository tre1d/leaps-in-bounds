module

public import LeapsInBounds.Proofs.BookRamsey611.RegularProfileObstructionCyclotomic
public import LeapsInBounds.Proofs.BookRamsey611.ReciprocalMinpolyDegree
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.Tactic.NormNum.IsSquare

@[expose] public section

/-!
# From a nonsquare norm to the trace contribution

The checked reciprocal polynomial is the minimal polynomial of
`z + z⁻¹`. Its evaluation at eleven is the norm of `11 - (z + z⁻¹)`.
The nonsquare norm forces a quadratic minimal polynomial over the real
cyclotomic field, so the normalized trace back to the rationals vanishes.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open Polynomial IntermediateField

theorem regularRealCyclotomic_minpoly {K : Type*} [Field K] [Algebra ℚ K] {n : Nat}
    (hlo : 3 ≤ n) (hhi : n ≤ 70) {z : K} (hz : IsPrimitiveRoot z n) :
    regularRealCyclotomicPolynomial n = minpoly ℚ (z + z⁻¹) := by
  have hpos : 0 < n := by omega
  have hzne : z ≠ 0 := by
    rintro rfl
    have h := hz.pow_eq_one
    rw [zero_pow hpos.ne'] at h
    exact zero_ne_one h
  have hzi : IsIntegral ℚ z := (hz.isIntegral hpos).tower_top
  have hi : IsIntegral ℚ (z + z⁻¹) := hzi.add hzi.inv
  obtain ⟨hm, hd, hc⟩ := regularRealCyclotomic_polynomial_degree hlo hhi
  have hzDegree := minpoly_natDegree_le_twice_reciprocal_sum hzne hi
  have : NeZero (n : ℚ) := ⟨by exact_mod_cast hpos.ne'⟩
  have hcmin : cyclotomic n ℚ = minpoly ℚ z :=
    hz.minpoly_eq_cyclotomic_of_irreducible (cyclotomic.irreducible_rat hpos)
  rw [← hcmin, hc] at hzDegree
  apply eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) hm
    (minpoly.dvd ℚ _ (regularRealCyclotomic_polynomial_root hlo hhi hz))
  omega

theorem regular_order_two_nextCoeff_zero {K : Type*} [Field K] [Algebra ℚ K]
    (a z : K) (hz : IsPrimitiveRoot z 2) (ha : 11 - (a / 2) ^ 2 = z + z⁻¹) :
    (minpoly ℚ a).nextCoeff = 0 := by
  have : CharZero K := algebraRat.charZero K
  have hzone : z ≠ 1 := by
    rintro rfl
    have he := hz.eq_orderOf
    simp at he
  have hzz : (z - 1) * (z + 1) = 0 := by linear_combination hz.pow_eq_one
  have hzp := (mul_eq_zero.mp hzz).resolve_left (sub_ne_zero.mpr hzone)
  have hzm : z = -1 := by linear_combination hzp
  simp [hzm] at ha
  let p : ℚ[X] := X ^ 2 - C 52
  have hns : ¬ IsSquare (52 : ℚ) := by norm_num
  have hirr : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two fun x hx =>
    hns ⟨x, by simpa [pow_two] using hx.symm⟩
  have hroot : aeval a p = 0 := by
    simp only [p, map_sub, map_pow, aeval_X, map_ofNat]
    linear_combination -4 * ha
  have hmonic : p.Monic := monic_X_pow_sub_C 52 (by decide)
  rw [← minpoly.eq_of_irreducible_of_monic hirr hroot hmonic]
  norm_num [p, natDegree_X_pow_sub_C, nextCoeff, coeff_sub, coeff_X_pow, coeff_C]

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.regularRealCyclotomic_minpoly
