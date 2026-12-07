module

public import LeapsInBounds.Proofs.BookRamsey611.CleanSpectralObstruction
public import LeapsInBounds.Proofs.BookRamsey611.CleanTriangleTraceConstants
public import LeapsInBounds.Proofs.BookRamsey611.RationalQuadraticTrace

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

theorem ambient_clean_trace_bound {A : V → V → ℤ} (h : Avoiding A) {e₀ : ℤ}
    (he : e₀ ≤ (Module.finrank ℚ (cleanSquareEigenspace A) : ℤ)) :
    (shiftedSignMatrix A).trace ^ 2 ≤
      (35 - e₀) * ((shiftedSignMatrix A * shiftedSignMatrix A).trace - 44 * e₀) := by
  let M := (shiftedSignMatrix A).map (Int.castRingHom ℚ)
  let U := cleanSquareEigenspace A
  have hsymm : M.IsSymm := by
    ext i j
    change (shiftedSignMatrix A j i : ℚ) = (shiftedSignMatrix A i j : ℚ)
    rw [shiftedSignMatrix_symm h j i]
  have hU (x : V → ℚ) (hx : x ∈ U) : M.mulVecLin x ∈ U :=
    cleanSquareEigenspace_invariant A hx
  have hsq (x : V → ℚ) (hx : x ∈ U) : M.mulVecLin (M.mulVecLin x) = (44 : ℚ) • x :=
    (mem_cleanSquareEigenspace A x).mp hx
  let T := M.mulVecLin.restrict hU
  have hTsq (x : U) : T (T x) = (44 : ℚ) • x := by
    apply Subtype.ext
    exact hsq x x.property
  have ht := (quadratic44_trace_zero_and_even T hTsq).1
  have hbound := symmetric_trace_bound_of_square44 M hsymm U hU hsq ht
  have hmtrace : M.trace = ((shiftedSignMatrix A).trace : ℚ) := by
    simp [M, Matrix.trace, Matrix.diag]
  have hsquaretrace : (M * M).trace = ((shiftedSignMatrix A * shiftedSignMatrix A).trace : ℚ) := by
    rw [show M * M = (shiftedSignMatrix A * shiftedSignMatrix A).map (Int.castRingHom ℚ) from
      (Matrix.map_mul (f := Int.castRingHom ℚ) (L := shiftedSignMatrix A) (M := shiftedSignMatrix A)).symm]
    simp [Matrix.trace, Matrix.diag]
  let k := (Module.finrank ℚ U : ℚ)
  have hk : k ≤ 35 := by
    have hdim := Submodule.finrank_le U
    rw [Module.finrank_fintype_fun_eq_card] at hdim
    have : Module.finrank ℚ U ≤ 35 := by simpa using hdim
    change (Module.finrank ℚ U : ℚ) ≤ 35
    exact_mod_cast this
  have he' : (e₀ : ℚ) ≤ k := by
    change (e₀ : ℚ) ≤ (Module.finrank ℚ (cleanSquareEigenspace A) : ℚ)
    exact_mod_cast he
  have hweighted :
      (35 - k) * ((M * M).trace - 44 * k) ≤
        (35 - (e₀ : ℚ)) * ((M * M).trace - 44 * (e₀ : ℚ)) := by
    apply mul_le_mul (by linarith) (by linarith) hbound.1
    linarith
  have hrational := hbound.2.1.trans hweighted
  rw [hmtrace, hsquaretrace] at hrational
  exact_mod_cast hrational

theorem clean_profile_excluded_of_eigenspace_bound {A : V → V → ℤ} (h : Avoiding A)
    {c : CleanTriangleCertificate} (hc : c ∈ cleanTriangleCertificateBatches.flatten)
    (hp : profileOf A = c.profile)
    (he : cleanEigenspaceLowerBound c ≤ (Module.finrank ℚ (cleanSquareEigenspace A) : ℤ)) : False :=
  (not_lt_of_ge (ambient_clean_trace_bound h he)) (clean_trace_comparison h hc hp).2

#print axioms ambient_clean_trace_bound
#print axioms clean_profile_excluded_of_eigenspace_bound

end LeapsInBounds.Proofs.BookRamsey611
