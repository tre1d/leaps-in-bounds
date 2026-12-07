module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedCleanSpectralProfiles
public import LeapsInBounds.Proofs.BookRamsey611.RegularMatrixTraceReduction
public import LeapsInBounds.Proofs.BookRamsey611.RegularProfileObstructionFieldTrace
public import LeapsInBounds.Proofs.BookRamsey611.RegularSimpleNorm
public import LeapsInBounds.Proofs.BookRamsey611.RegularIntermediateRootTrace
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open LeapsInBounds.BookRamsey

private theorem regular_eigenvalue_nextCoeff (a z : AlgebraicClosure ℚ) (n : ℕ)
    (hn : 2 ≤ n) (hhi : n ≤ 70) (hz : IsPrimitiveRoot z n)
    (heq : 11 - (a / 2) ^ 2 = z + z⁻¹) : (minpoly ℚ a).nextCoeff = 0 := by
  by_cases hn2 : n = 2
  · subst n
    exact regular_order_two_nextCoeff_zero a z hz heq
  have hlo : 3 ≤ n := by omega
  have hμ : IsIntegral ℚ (z + z⁻¹) := Algebra.IsIntegral.isIntegral _
  have ha : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral _
  have heval : ¬ IsSquare ((minpoly ℚ (z + z⁻¹)).eval 11) := by
    rw [← regularRealCyclotomic_minpoly hlo hhi hz, regularRealCyclotomic_polynomial_eval hlo hhi]
    exact regularNorm_not_square hn hhi
  apply minpoly_nextCoeff_zero_of_nonsquare_deficit ha hμ heq
  simpa using simple_sub_gen_not_square_of_eval (z + z⁻¹) hμ 11 heval

/-- Every red–blue coloring on 35 vertices has a red six-page or blue eleven-page book. -/
theorem book_ramsey_6_11_upper_35 : UpperBound 6 11 35 := by
  apply upperBound_of_no_avoiding
  intro A h
  exact regular_profile_excluded_of_eigenvalue_coeff (K := AlgebraicClosure ℚ) h
    (avoiding_deviation_eq_zero h) regular_eigenvalue_nextCoeff

#print axioms book_ramsey_6_11_upper_35

end LeapsInBounds.Proofs.BookRamsey611
