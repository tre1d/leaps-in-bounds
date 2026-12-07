module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleCleanCertificate
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# Clean vertices and the 44-eigenspace

A vector supported on clean vertices and having coordinate sum zero lies in the
44-eigenspace of the square of the shifted sign matrix.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

/-- The shifted sign matrix acting on rational column vectors. -/
def shiftedSignOperator (A : V → V → ℤ) : Module.End ℚ (V → ℚ) :=
  ((shiftedSignMatrix A).map (Int.castRingHom ℚ)).mulVecLin

/-- Extend a vector on the chosen vertices by zero. -/
def cleanExtend (C : Finset V) : (C → ℚ) →ₗ[ℚ] (V → ℚ) where
  toFun x i := if hi : i ∈ C then x ⟨i, hi⟩ else 0
  map_add' x y := by
    funext i
    by_cases hi : i ∈ C <;> simp [hi]
  map_smul' a x := by
    funext i
    by_cases hi : i ∈ C <;> simp [hi]

theorem cleanExtend_injective (C : Finset V) : Function.Injective (cleanExtend C) := by
  intro x y heq
  funext i
  simpa [cleanExtend, i.property] using congrFun heq i.val

/-- The coordinate sum on the chosen vertices. -/
def cleanCoordinateSum (C : Finset V) : (C → ℚ) →ₗ[ℚ] ℚ where
  toFun x := ∑ i, x i
  map_add' x y := Finset.sum_add_distrib
  map_smul' a x := by
    change (∑ i, a * x i) = a * ∑ i, x i
    exact (Finset.mul_sum _ _ _).symm

theorem sum_cleanExtend (C : Finset V) (x : C → ℚ) :
    (∑ i, cleanExtend C x i) = cleanCoordinateSum C x := by
  unfold cleanCoordinateSum
  change (∑ i, if hi : i ∈ C then x ⟨i, hi⟩ else 0) = ∑ i, x i
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun i _ hi => dite_eq_right hi),
    ← Finset.sum_attach C (fun i => if hi : i ∈ C then x ⟨i, hi⟩ else 0)]
  simp

/-- The zero-sum subspace on the chosen vertices, embedded in the ambient space. -/
def cleanSupportSpace (C : Finset V) : Submodule ℚ (V → ℚ) :=
  (LinearMap.ker (cleanCoordinateSum C)).map (cleanExtend C)

theorem cleanSupportSpace_finrank (C : Finset V) (hn : C.Nonempty) :
    Module.finrank ℚ (cleanSupportSpace C) = C.card - 1 := by
  have hsum : cleanCoordinateSum C ≠ 0 := by
    obtain ⟨i, hi⟩ := hn
    intro heq
    have := LinearMap.congr_fun heq (Pi.single (⟨i, hi⟩ : C) 1)
    simp [cleanCoordinateSum] at this
  have hd := Module.Dual.finrank_ker_add_one_of_ne_zero hsum
  simp at hd
  rw [cleanSupportSpace, ← ((LinearMap.ker (cleanCoordinateSum C)).equivMapOfInjective
    (cleanExtend C) (cleanExtend_injective C)).finrank_eq]
  omega

/-- The rational 44-eigenspace of the square of the shifted sign operator. -/
def cleanSquareEigenspace (A : V → V → ℤ) : Submodule ℚ (V → ℚ) :=
  LinearMap.ker ((shiftedSignOperator A).comp (shiftedSignOperator A) -
    (44 : ℚ) • LinearMap.id)

theorem mem_cleanSquareEigenspace (A : V → V → ℤ) (x : V → ℚ) :
    x ∈ cleanSquareEigenspace A ↔
      shiftedSignOperator A (shiftedSignOperator A x) = (44 : ℚ) • x := by
  simp [cleanSquareEigenspace, sub_eq_zero]

theorem shiftedSignOperator_square_of_cleanSupport (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) {x : V → ℚ}
    (hs : ∀ i ∉ C, x i = 0) (hz : ∑ i, x i = 0) :
    shiftedSignOperator A (shiftedSignOperator A x) = (44 : ℚ) • x := by
  have hentry (i j : V) :
      ((shiftedSignMatrix A * shiftedSignMatrix A) i j : ℚ) =
        (if i = j then (35 + (3 + 2 * (dev A i : ℚ)) ^ 2) else 0) - 1 -
          4 * (deficit A i j : ℚ) := by
    rw [shiftedSignMatrix_square h]
    by_cases he : i = j
    · subst j
      simp [onesMatrix, deficitMatrix, Matrix.sub_apply, zsmul_eq_mul]
    · simp [he, onesMatrix, deficitMatrix, Matrix.sub_apply, zsmul_eq_mul]
  have hclean (i : V) (hi : i ∈ C) : dev A i = 0 ∧ rowDeficit A i = 0 :=
    (Finset.mem_filter.mp (hC hi)).2
  have hdef (i j : V) : (deficit A i j : ℚ) * x j = 0 := by
    by_cases hj : j ∈ C
    · rw [deficit_symm h.symm i j, clean_deficit_zero h j (hclean j hj).2 i]
      simp
    · rw [hs j hj, mul_zero]
  have hdiag (i : V) : (35 + (3 + 2 * (dev A i : ℚ)) ^ 2) * x i = 44 * x i := by
    by_cases hi : i ∈ C
    · norm_num [(hclean i hi).1]
    · rw [hs i hi, mul_zero, mul_zero]
  funext i
  change (((shiftedSignMatrix A).map (Int.castRingHom ℚ)).mulVec
    (((shiftedSignMatrix A).map (Int.castRingHom ℚ)).mulVec x)) i = 44 * x i
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul]
  change (∑ j, ((shiftedSignMatrix A * shiftedSignMatrix A) i j : ℚ) * x j) = 44 * x i
  simp only [hentry, sub_mul, Finset.sum_sub_distrib, one_mul, mul_assoc, hdef, mul_zero,
    sub_zero, hz]
  simp [ite_mul, hdiag]

theorem cleanSupportSpace_le_squareEigenspace (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) : cleanSupportSpace C ≤ cleanSquareEigenspace A := by
  rintro _ ⟨x, hx, rfl⟩
  apply (mem_cleanSquareEigenspace _ _).mpr
  refine shiftedSignOperator_square_of_cleanSupport h C hC (fun i hi => ?_) ?_
  · simp [cleanExtend, hi]
  · rwa [sum_cleanExtend, ← LinearMap.mem_ker]

theorem cleanSquareEigenspace_invariant (A : V → V → ℤ) {x : V → ℚ}
    (hx : x ∈ cleanSquareEigenspace A) :
    shiftedSignOperator A x ∈ cleanSquareEigenspace A := by
  rw [mem_cleanSquareEigenspace] at hx ⊢
  rw [hx, map_smul]

/-- The largest invariant subspace of the zero-sum subspace on the chosen clean vertices. -/
def cleanInvariantSupportSpace (A : V → V → ℤ) (C : Finset V) : Submodule ℚ (V → ℚ) :=
  cleanSupportSpace C ⊓ (cleanSupportSpace C).comap (shiftedSignOperator A)

theorem cleanInvariantSupportSpace_invariant (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) {x : V → ℚ} (hx : x ∈ cleanInvariantSupportSpace A C) :
    shiftedSignOperator A x ∈ cleanInvariantSupportSpace A C := by
  obtain ⟨hx, hTx⟩ := hx
  refine ⟨hTx, ?_⟩
  change shiftedSignOperator A (shiftedSignOperator A x) ∈ cleanSupportSpace C
  rw [(mem_cleanSquareEigenspace _ _).mp (cleanSupportSpace_le_squareEigenspace h C hC hx)]
  exact (cleanSupportSpace C).smul_mem _ hx

private theorem cleanSupportSpace_inf_image (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) :
    cleanSupportSpace C ⊓ (cleanSupportSpace C).map (shiftedSignOperator A) =
      cleanInvariantSupportSpace A C := by
  have hsq (x : V → ℚ) (hx : x ∈ cleanSupportSpace C) :=
    (mem_cleanSquareEigenspace _ _).mp (cleanSupportSpace_le_squareEigenspace h C hC hx)
  ext x
  constructor
  · rintro ⟨hx, y, hy, rfl⟩
    refine ⟨hx, ?_⟩
    change shiftedSignOperator A (shiftedSignOperator A y) ∈ cleanSupportSpace C
    rw [hsq y hy]
    exact (cleanSupportSpace C).smul_mem _ hy
  · rintro ⟨hx, hTx⟩
    refine ⟨hx, (44 : ℚ)⁻¹ • shiftedSignOperator A x, (cleanSupportSpace C).smul_mem _ hTx, ?_⟩
    rw [map_smul, hsq x hx, smul_smul]
    norm_num

theorem cleanSquareEigenspace_finrank_bound (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) (hn : C.Nonempty) :
    2 * (C.card - 1) ≤ Module.finrank ℚ (cleanSquareEigenspace A) +
      Module.finrank ℚ (cleanInvariantSupportSpace A C) := by
  let T := shiftedSignOperator A
  let W := cleanSupportSpace C
  let E := cleanSquareEigenspace A
  have hWE : W ≤ E := cleanSupportSpace_le_squareEigenspace h C hC
  have hTv : Function.Injective (T.domRestrict W) := by
    intro x y heq
    have hTx : T x.val = T y.val := heq
    have hsx := (mem_cleanSquareEigenspace A x).mp (hWE x.property)
    have hsy := (mem_cleanSquareEigenspace A y).mp (hWE y.property)
    apply Subtype.ext
    exact smul_right_injective (V → ℚ) (show (44 : ℚ) ≠ 0 by norm_num)
      (hsx.symm.trans ((congrArg T hTx).trans hsy))
  have himg := LinearMap.finrank_range_of_inj hTv
  rw [LinearMap.range_domRestrict] at himg
  have hsup : W ⊔ W.map T ≤ E := by
    refine sup_le hWE ?_
    rintro _ ⟨x, hx, rfl⟩
    exact cleanSquareEigenspace_invariant A (hWE hx)
  have hr := W.finrank_sup_add_finrank_inf_eq (W.map T)
  rw [cleanSupportSpace_inf_image h C hC, himg, cleanSupportSpace_finrank C hn] at hr
  have hle := Submodule.finrank_mono hsup
  change _ ≤ Module.finrank ℚ (cleanSquareEigenspace A) at hle
  omega

section SymmetricTrace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private abbrev dotForm : LinearMap.BilinForm ℚ (ι → ℚ) := dotProductBilin ℚ ℚ

omit [DecidableEq ι] in
private theorem dotForm_isCompl (U : Submodule ℚ (ι → ℚ)) :
    IsCompl U (dotForm.orthogonal U) := by
  apply (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint (B := dotForm) ?_).mpr
  · rw [disjoint_iff_inf_le]
    rintro x ⟨hx, horth⟩
    rw [dotProduct_self_eq_zero.mp (horth x hx)]
    exact Submodule.zero_mem _
  · intro x y heq
    exact (dotProduct_comm y x).trans heq

private theorem toMatrix'_isSymm_of_dot {F : Module.End ℚ (ι → ℚ)}
    (hF : ∀ x y, x ⬝ᵥ F y = y ⬝ᵥ F x) : (LinearMap.toMatrix' F).IsSymm := by
  ext i j
  simpa [LinearMap.toMatrix'_apply, single_dotProduct] using hF (Pi.single j 1) (Pi.single i 1)

omit [DecidableEq ι] in
private theorem trace_mul_sum_of_isSymm (S T : Matrix ι ι ℚ) (hT : T.IsSymm) :
    (S * T).trace = ∑ ij : ι × ι, S ij.1 ij.2 * T ij.1 ij.2 := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, ← hT.apply]

/-- Remove an invariant trace-zero subspace on which the square is `44 I`, then apply
Cauchy–Schwarz to the entries of the remaining symmetric operator and projection. -/
theorem symmetric_trace_bound_of_square44 (M : Matrix ι ι ℚ) (hM : M.IsSymm)
    (U : Submodule ℚ (ι → ℚ)) (hU : ∀ x ∈ U, M.mulVecLin x ∈ U)
    (hs : ∀ x ∈ U, M.mulVecLin (M.mulVecLin x) = (44 : ℚ) • x)
    (ht : LinearMap.trace ℚ U (M.mulVecLin.restrict hU) = 0) :
    let k := (Module.finrank ℚ U : ℚ)
    let r := (Fintype.card ι : ℚ) - k
    let t := M.trace
    let q := (M * M).trace - 44 * k
    0 ≤ q ∧ t ^ 2 ≤ r * q ∧
      (t ^ 2 = r * q → r ≠ 0 →
        (r • M - t • 1) * (M * M - (44 : ℚ) • 1) = 0) := by
  dsimp only
  let T := M.mulVecLin
  let U' := dotForm.orthogonal U
  let hc : IsCompl U U' := dotForm_isCompl U
  let P := U.projection U' hc
  let Q := U'.projection U hc.symm
  have hP (x : ι → ℚ) : P x ∈ U := Submodule.projection_apply_mem hc x
  have hQ (x : ι → ℚ) : Q x ∈ U' := Submodule.projection_apply_mem hc.symm x
  have hPQ (x : ι → ℚ) : P x + Q x = x := Submodule.projection_add_projection_eq_self hc x
  have horth (x y : ι → ℚ) : P x ⬝ᵥ Q y = 0 := hQ y _ (hP x)
  have hQU' (x : ι → ℚ) (hx : x ∈ U') : Q x = x :=
    Submodule.projection_apply_of_mem_left hc.symm hx
  have hT (x y : ι → ℚ) : x ⬝ᵥ T y = y ⬝ᵥ T x := hM.dotProduct_mulVec_comm
  have hTU' (x : ι → ℚ) (hx : x ∈ U') : T x ∈ U' := by
    intro y hy
    change y ⬝ᵥ T x = 0
    rw [hT, dotProduct_comm]
    exact hx _ (hU y hy)
  have hcomm (x : ι → ℚ) : Q (T x) = T (Q x) := by
    nth_rw 1 [← hPQ x]
    rw [map_add, map_add, Submodule.projection_apply_of_mem_right hc.symm (hU _ (hP x)),
      zero_add, hQU' _ (hTU' _ (hQ x))]
  have hQs (x y : ι → ℚ) : x ⬝ᵥ Q y = y ⬝ᵥ Q x := by
    calc
      x ⬝ᵥ Q y = Q x ⬝ᵥ Q y := by nth_rw 1 [← hPQ x]; rw [add_dotProduct, horth, zero_add]
      _ = Q y ⬝ᵥ Q x := dotProduct_comm _ _
      _ = y ⬝ᵥ Q x := by nth_rw 2 [← hPQ y]; rw [add_dotProduct, horth, zero_add]
  let N := LinearMap.toMatrix' (T * Q)
  let B := LinearMap.toMatrix' Q
  have hBs : B.IsSymm := toMatrix'_isSymm_of_dot hQs
  have hNs : N.IsSymm := toMatrix'_isSymm_of_dot (by
    intro x y
    change x ⬝ᵥ T (Q y) = y ⬝ᵥ T (Q x)
    calc
      _ = Q y ⬝ᵥ T x := hT _ _
      _ = T x ⬝ᵥ Q y := dotProduct_comm _ _
      _ = y ⬝ᵥ Q (T x) := hQs _ _
      _ = _ := by rw [hcomm])
  have hQsq : Q * Q = Q := Submodule.isIdempotentElem_projection hc.symm
  have hBsq : B * B = B := by rw [← LinearMap.toMatrix'_mul, hQsq]
  have hNQ : N * B = N := by
    change LinearMap.toMatrix' (T * Q) * LinearMap.toMatrix' Q = _
    rw [← LinearMap.toMatrix'_mul, mul_assoc, hQsq]
  have hsplit : T * P + T * Q = T := by
    rw [← mul_add]
    rw [Submodule.projection_add_projection_eq_id hc]
    exact mul_one T
  have htraceP : LinearMap.trace ℚ (ι → ℚ) P = (Module.finrank ℚ U : ℚ) := by
    have hid : IsIdempotentElem P := Submodule.isIdempotentElem_projection hc
    rw [LinearMap.IsProj.trace ((LinearMap.isProj_range_iff_isIdempotentElem P).mpr hid)]
    exact congrArg (fun U : Submodule ℚ (ι → ℚ) => (Module.finrank ℚ U : ℚ))
      (Submodule.range_projection hc)
  have htraceTP : LinearMap.trace ℚ (ι → ℚ) (T * P) = 0 := by
    have hcomp : T * P = U.subtype ∘ₗ (T.restrict hU) ∘ₗ U.projectionOnto U' hc := rfl
    rw [hcomp, LinearMap.trace_comp_cycle, Submodule.projectionOnto_comp_subtype]
    exact ht
  have htraceN : N.trace = M.trace := by
    rw [← Matrix.trace_toLin'_eq N]
    change LinearMap.trace ℚ (ι → ℚ) (LinearMap.toMatrix'.symm N) = M.trace
    rw [show LinearMap.toMatrix'.symm N = T * Q by exact LinearEquiv.symm_apply_apply _ _]
    have he := congrArg (LinearMap.trace ℚ (ι → ℚ)) hsplit
    rwa [map_add, htraceTP, zero_add, show T = M.toLin' from rfl, Matrix.trace_toLin'_eq] at he
  have htraceB : B.trace = (Fintype.card ι : ℚ) - (Module.finrank ℚ U : ℚ) := by
    rw [← Matrix.trace_toLin'_eq B]
    change LinearMap.trace ℚ (ι → ℚ) (LinearMap.toMatrix'.symm B) = _
    rw [show LinearMap.toMatrix'.symm B = Q by exact LinearEquiv.symm_apply_apply _ _]
    have he := congrArg (LinearMap.trace ℚ (ι → ℚ)) (Submodule.projection_add_projection_eq_id hc)
    rw [map_add, htraceP, LinearMap.trace_id] at he
    simp only [Module.finrank_fintype_fun_eq_card] at he
    linarith
  have hTTP : T * T * P = (44 : ℚ) • P := LinearMap.ext (fun x => hs _ (hP x))
  have hTTQ : T * T * Q = T * T - (44 : ℚ) • P := by
    rw [show Q = LinearMap.id - P from Submodule.projection_eq_id_sub_projection hc]
    change T * T * (1 - P) = _
    rw [mul_sub, mul_one, hTTP]
  have htraceNN : (N * N).trace = (M * M).trace - 44 * (Module.finrank ℚ U : ℚ) := by
    change (LinearMap.toMatrix' (T * Q) * LinearMap.toMatrix' (T * Q)).trace = _
    rw [← LinearMap.toMatrix'_mul, ← Matrix.trace_toLin'_eq]
    change LinearMap.trace ℚ (ι → ℚ) (LinearMap.toMatrix'.symm
      (LinearMap.toMatrix' (T * Q * (T * Q)))) = _
    rw [LinearEquiv.symm_apply_apply]
    have hQT : Q * T = T * Q := LinearMap.ext hcomm
    rw [mul_assoc, ← mul_assoc Q T Q, hQT, mul_assoc T Q Q, hQsq,
      ← mul_assoc, hTTQ, map_sub, map_smul, htraceP, smul_eq_mul]
    rw [show T * T = (M * M).toLin' from (Matrix.mulVecLin_mul _ _).symm,
      Matrix.trace_toLin'_eq]
  have hsumNN := trace_mul_sum_of_isSymm N N hNs
  have hsumBB := trace_mul_sum_of_isSymm B B hBs
  have hsumNB := trace_mul_sum_of_isSymm N B hBs
  rw [htraceNN] at hsumNN
  rw [hBsq, htraceB] at hsumBB
  conv at hsumNN => rhs; simp only [← sq]
  conv at hsumBB => rhs; simp only [← sq]
  rw [hNQ, htraceN] at hsumNB
  constructor
  · rw [hsumNN]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · rw [hsumNN, hsumBB, hsumNB, mul_comm]
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  · intro heq hrnz
    let r := (Fintype.card ι : ℚ) - (Module.finrank ℚ U : ℚ)
    let t := M.trace
    have hsum : (∑ ij : ι × ι, (r * N ij.1 ij.2 - t * B ij.1 ij.2)^2) = 0 := by
      calc
        _ = ∑ ij : ι × ι, (r^2 * N ij.1 ij.2 ^ 2 - (2*r*t) * (N ij.1 ij.2 * B ij.1 ij.2)
          + t^2 * B ij.1 ij.2 ^ 2) := Finset.sum_congr rfl fun _ _ => by ring
        _ = 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
          simp_rw [← Finset.mul_sum, ← hsumNN, ← hsumBB, ← hsumNB]
          linear_combination -r * heq
    have hscalar : r • N = t • B := by
      ext i j
      exact sub_eq_zero.mp ((Finset.sum_sq_eq_zero_iff Finset.univ _).mp hsum (i, j)
        (Finset.mem_univ _))
    have hscalar' : r • (T * Q) = t • Q := by
      apply (LinearMap.toMatrix' (R := ℚ)).injective
      simpa only [map_smul] using hscalar
    have hprod : (r • T - t • 1) * (T * T - (44 : ℚ) • 1) = 0 := by
      apply LinearMap.ext
      intro x
      let y := (T * T - (44 : ℚ) • 1) x
      have hPy : P y = 0 := by
        change P (T (T x) - (44 : ℚ) • x) = 0
        have hPc (z : ι → ℚ) : P (T z) = T (P z) := by
          have h₁ := hPQ (T z)
          have h₂ := congrArg T (hPQ z)
          rw [map_add] at h₂
          exact add_right_cancel (by rw [hcomm] at h₁; exact h₁.trans h₂.symm)
        rw [map_sub, map_smul, hPc, hPc, hs _ (hP x), sub_self]
      have hQy : Q y = y := by simpa [hPy] using hPQ y
      have he := LinearMap.congr_fun hscalar' y
      change r • T (Q y) = t • Q y at he
      rw [hQy] at he
      exact sub_eq_zero.mpr he
    have he := congrArg (LinearMap.toMatrix' (R := ℚ) (n := ι) (m := ι)) hprod
    simpa [LinearMap.toMatrix'_mul, T, ← Matrix.toLin'_apply', LinearMap.toMatrix'_toLin'] using he

end SymmetricTrace

end LeapsInBounds.Proofs.BookRamsey611
