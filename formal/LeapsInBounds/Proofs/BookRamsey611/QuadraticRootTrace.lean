module

public import LeapsInBounds.Proofs.BookRamsey611.RationalQuadraticTrace
public import Mathlib.RingTheory.Trace.Basic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open IntermediateField

variable {F L : Type*} [Field F] [Field L] [Algebra ℚ F] [Algebra ℚ L] [Algebra F L]
  [IsScalarTower ℚ F L] [FiniteDimensional ℚ F] [FiniteDimensional ℚ L] [FiniteDimensional F L]

/-- A root of a nonsquare quadratic over an intermediate field contributes no rational trace. -/
theorem minpoly_nextCoeff_zero_of_nonsquare_quadratic (a : L) (s : F)
    (hs : a ^ 2 = algebraMap F L s) (hns : ¬ IsSquare s) : (minpoly ℚ a).nextCoeff = 0 := by
  have hscalar (x : L) : Algebra.lmul F L a (Algebra.lmul F L a x) = s • x := by
    change a * (a * x) = s • x
    rw [← mul_assoc, ← pow_two, hs, Algebra.smul_def]
  have htrace : Algebra.trace F L a = 0 := by
    rw [Algebra.trace_apply]
    exact (quadratic_trace_zero_and_even (Algebra.lmul F L a) hns hscalar).1
  have htraceQ : Algebra.trace ℚ L a = 0 := by
    rw [← Algebra.trace_trace (S := F), htrace, map_zero]
  rw [trace_eq_finrank_mul_minpoly_nextCoeff] at htraceQ
  have hdim : 0 < Module.finrank ℚ⟮a⟯ L := Module.finrank_pos
  have hcast : ((Module.finrank ℚ⟮a⟯ L : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hdim.ne'
  exact neg_eq_zero.mp ((mul_eq_zero.mp htraceQ).resolve_left hcast)

/-- Scaling the root by two leaves the same obstruction to a nonzero next coefficient. -/
theorem minpoly_nextCoeff_zero_of_nonsquare_half [CharZero F] [CharZero L] (a : L) (s : F)
    (hs : (a / 2) ^ 2 = algebraMap F L s) (hns : ¬ IsSquare s) : (minpoly ℚ a).nextCoeff = 0 := by
  have hscaled : a ^ 2 = algebraMap F L (4 * s) := by
    simp only [map_mul, map_ofNat]
    rw [div_pow] at hs
    norm_num at hs
    simpa [mul_comm] using (div_eq_iff (by norm_num : (4 : L) ≠ 0)).mp hs
  have hnscaled : ¬ IsSquare (4 * s) := by
    rintro ⟨b, hb⟩
    apply hns
    refine ⟨b / 2, ?_⟩
    rw [← pow_two, div_pow, show (2 : F) ^ 2 = 4 by norm_num]
    exact (eq_div_iff (by norm_num : (4 : F) ≠ 0)).mpr (by simpa [mul_comm, pow_two] using hb)
  exact minpoly_nextCoeff_zero_of_nonsquare_quadratic a (4 * s) hscaled hnscaled

#print axioms minpoly_nextCoeff_zero_of_nonsquare_half

end LeapsInBounds.Proofs.BookRamsey611
