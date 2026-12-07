module

public import LeapsInBounds.Proofs.BookRamsey611.RegularProfileObstructionSpectrum
public import LeapsInBounds.Proofs.BookRamsey611.RegularTraceBridge

@[expose] public section

/-!
# Applying the trace constraint to the regular profile

Adding `J / 35` to the shifted sign matrix changes its eigenvalue on the
constant vectors from `-1` to `0`. Its trace is then `-104`. Every nonzero
eigenvalue comes from a vector of coordinate sum zero, where the square
identity determines the corresponding deficit eigenvalue.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators Matrix

variable {A : V → V → ℤ}

/-- The shifted sign matrix with its action on the constant vectors removed. -/
def regularTraceMatrix (A : V → V → ℤ) : Matrix V V ℚ :=
  (shiftedSignMatrix A).map (Int.cast : ℤ → ℚ) +
    (35 : ℚ)⁻¹ • (onesMatrix.map (Int.cast : ℤ → ℚ))

theorem regularTraceMatrix_trace (hzero : ∀ i, dev A i = 0) :
    (regularTraceMatrix A).trace = -104 := by
  norm_num [regularTraceMatrix, Matrix.trace, Matrix.diag, Matrix.add_apply, Matrix.smul_apply,
    shiftedSignMatrix_diag, hzero, onesMatrix, Finset.sum_add_distrib, V]

/-- A nonzero eigenvalue of the trace matrix determines a deficit eigenvalue
on the same vector, which necessarily has coordinate sum zero. -/
theorem regularTraceMatrix_deficit_eigenvalue {K : Type*} [Field K] [Algebra ℚ K]
    (h : Avoiding A) (hzero : ∀ i, dev A i = 0) {a : K} {v : V → K} (ha : a ≠ 0)
    (hv : (regularTraceMatrix A).map (algebraMap ℚ K) *ᵥ v = a • v) :
    ((deficitMatrix A).map (Int.cast : ℤ → K)).mulVec v = (11 - (a / 2) ^ 2) • v := by
  let : CharZero K := algebraRat.charZero K
  let M := (shiftedSignMatrix A).map (Int.cast : ℤ → K)
  let J := onesMatrix.map (Int.cast : ℤ → K)
  let D := (deficitMatrix A).map (Int.cast : ℤ → K)
  have hmap : (regularTraceMatrix A).map (algebraMap ℚ K) = M + (35 : K)⁻¹ • J := by
    ext i j
    simp [regularTraceMatrix, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, M, J, onesMatrix]
  rw [hmap] at hv
  have hcolM (j : V) : (∑ i, M i j) = -1 := by
    have hcol : (∑ i, shiftedSignMatrix A i j) = -1 := by
      calc
        (∑ i, shiftedSignMatrix A i j) = ∑ i, shiftedSignMatrix A j i :=
          Finset.sum_congr rfl fun i _ => shiftedSignMatrix_symm h i j
        _ = -1 := by rw [shiftedSignMatrix_row_sum h, hzero]; norm_num
    change (∑ i, (shiftedSignMatrix A i j : K)) = -1
    rw [← Int.cast_sum, hcol]
    norm_num
  have hcol (j : V) : (∑ i, (M + (35 : K)⁻¹ • J) i j) = 0 := by
    simp only [Matrix.add_apply, Matrix.smul_apply, Finset.sum_add_distrib, hcolM,
      J, onesMatrix, Matrix.map_apply, Matrix.of_apply, Int.cast_one, smul_eq_mul, mul_one]
    norm_num [V]
  have hproduct : a * (∑ i, v i) = 0 := by
    calc
      a * (∑ i, v i) = ∑ i, (a • v) i := by simp [Finset.mul_sum, Pi.smul_apply]
      _ = ∑ i, ((M + (35 : K)⁻¹ • J) *ᵥ v) i := by rw [hv]
      _ = 0 := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, hcol, zero_mul, Finset.sum_const_zero]
  have hsum : (∑ i, v i) = 0 := (mul_eq_zero.mp hproduct).resolve_left ha
  have hjv : J *ᵥ v = 0 := by
    ext i
    simp [J, onesMatrix, Matrix.mulVec, dotProduct, hsum]
  have hmv : M *ᵥ v = a • v := by
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, hjv, smul_zero, add_zero] using hv
  have hm2 : M * M = (44 : K) • (1 : Matrix V V K) - J - (4 : K) • D := by
    have hmapped := congrArg (Int.castRingHom K).mapMatrix (regular_shiftedSignMatrix_square h hzero)
    simp only [map_mul, map_sub, map_zsmul, map_one, RingHom.mapMatrix_apply] at hmapped
    rw [← Int.cast_smul_eq_zsmul (R := K), ← Int.cast_smul_eq_zsmul (R := K)] at hmapped
    simpa [M, J, D] using hmapped
  have heq : a • (a • v) = (44 : K) • v - (4 : K) • (D *ᵥ v) := by
    calc
      a • (a • v) = (M * M) *ᵥ v := by rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_smul, hmv]
      _ = (44 : K) • v - (4 : K) • (D *ᵥ v) := by
        rw [hm2, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          hjv, sub_zero, Matrix.smul_mulVec]
  change D *ᵥ v = _
  funext i
  have hi := congrFun heq i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
  linear_combination (1 / 4 : K) * hi

/-- The regular profile is impossible once the nonspecial deficit eigenvalues
force a zero next coefficient for the associated rational minimal polynomial. -/
theorem regular_profile_excluded_of_eigenvalue_coeff {K : Type*} [Field K] [Algebra ℚ K]
    [IsAlgClosed K] (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (hcoeff : ∀ (a z : K) (n : ℕ), 2 ≤ n → n ≤ 70 → IsPrimitiveRoot z n →
      11 - (a / 2) ^ 2 = z + z⁻¹ → (minpoly ℚ a).nextCoeff = 0) : False := by
  let : CharZero K := algebraRat.charZero K
  have hspectral (a : K) (v : V → K) (hv0 : v ≠ 0)
      (hv : (regularTraceMatrix A).map (algebraMap ℚ K) *ᵥ v = a • v) :
      a = algebraMap ℚ K 6 ∨ a = algebraMap ℚ K (-6) ∨ (minpoly ℚ a).nextCoeff = 0 := by
    by_cases ha : a = 0
    · subst a
      exact Or.inr (Or.inr (by simp [minpoly.zero, Polynomial.nextCoeff]))
    have hD := regularTraceMatrix_deficit_eigenvalue h hzero ha hv
    rcases regular_deficit_eigenvalue h hzero hv0 hD with htwo | ⟨n, hlo, hhi, z, hz, heq⟩
    · have hsq : a ^ 2 = (6 : K) ^ 2 := by linear_combination -4 * htwo
      rcases eq_or_eq_neg_of_sq_eq_sq a 6 hsq with hplus | hminus
      · exact Or.inl (by simpa using hplus)
      · exact Or.inr (Or.inl (by simpa using hminus))
    · exact Or.inr (Or.inr (hcoeff a z n hlo hhi hz heq))
  obtain ⟨z, hz⟩ := regular_trace_of_eigenvectors (K := K) (regularTraceMatrix A) hspectral
  rw [regularTraceMatrix_trace hzero] at hz
  have hz' : (-104 : ℤ) = 6 * z := by exact_mod_cast hz
  omega

end LeapsInBounds.Proofs.BookRamsey611
