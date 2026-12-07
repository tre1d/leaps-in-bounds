module

public import LeapsInBounds.Proofs.BookRamsey611.MatrixDeficit
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# The regular degree profile

When every deviation is zero, the deficit matrix has constant row sum two.
The shifted sign matrix commutes with it and has a particularly simple square
on the space of vectors of coordinate sum zero.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

/-- Every vertex of the regular profile has exactly two units of deficit. -/
theorem regular_rowDeficit (hzero : ∀ i, dev A i = 0) (i : V) :
    rowDeficit A i = 2 := by
  norm_num [dev_row_identity, devSum, hzero]

/-- Each positive deficit is an entire doubled pair or one of two unit edges. -/
theorem regular_deficit_neighbors (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (i : V) :
    (∃ j, j ≠ i ∧ deficit A i j = 2 ∧ ∀ k, k ≠ j → deficit A i k = 0) ∨
      ∃ j k, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧ deficit A i j = 1 ∧ deficit A i k = 1 ∧
        ∀ l, l ≠ j → l ≠ k → deficit A i l = 0 := by
  classical
  let w := deficit A i
  have hnon (j : V) : 0 ≤ w j := deficit_nonnegative h i j
  have hsum : (∑ j, w j) = 2 := regular_rowDeficit hzero i
  have hpos : ∃ j, 0 < w j := by
    by_contra! hle
    have hz (j : V) : w j = 0 := le_antisymm (hle j) (hnon j)
    simp [hz] at hsum
  obtain ⟨j, hj⟩ := hpos
  have hjne : j ≠ i := by
    rintro rfl
    simp [w, deficit_diag h] at hj
  have hsplit : (∑ x ∈ Finset.univ.erase j, w x) + w j = 2 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _), hsum]
  have hjle : w j ≤ 2 := by
    have hrest : 0 ≤ ∑ x ∈ Finset.univ.erase j, w x :=
      Finset.sum_nonneg fun x _ => hnon x
    omega
  by_cases hjtwo : w j = 2
  · refine Or.inl ⟨j, hjne, hjtwo, fun k hk => ?_⟩
    have hkle := Finset.single_le_sum (f := w) (fun x _ => hnon x)
      (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
    have hkn := hnon k
    change w k = 0
    omega
  have hjone : w j = 1 := by omega
  have hnext : ∃ k ∈ Finset.univ.erase j, 0 < w k := by
    by_contra! hle
    have hz : (∑ k ∈ Finset.univ.erase j, w k) = 0 :=
      Finset.sum_eq_zero fun k hk => le_antisymm (hle k hk) (hnon k)
    omega
  obtain ⟨k, hk, hkpos⟩ := hnext
  have hkne : k ≠ i := by
    rintro rfl
    simp [w, deficit_diag h] at hkpos
  have hjkne := (Finset.mem_erase.mp hk).1.symm
  have hsplit' : (∑ x ∈ (Finset.univ.erase j).erase k, w x) + w k + w j = 2 := by
    rw [Finset.sum_erase_add _ _ hk, hsplit]
  have hkone : w k = 1 := by
    have hrest : 0 ≤ ∑ x ∈ (Finset.univ.erase j).erase k, w x :=
      Finset.sum_nonneg fun x _ => hnon x
    omega
  refine Or.inr ⟨j, k, hjne, hkne, hjkne, hjone, hkone, fun l hlj hlk => ?_⟩
  have hl : l ∈ (Finset.univ.erase j).erase k :=
    Finset.mem_erase.mpr ⟨hlk, Finset.mem_erase.mpr ⟨hlj, Finset.mem_univ l⟩⟩
  have hlle := Finset.single_le_sum (f := w) (fun x _ => hnon x) hl
  have hln := hnon l
  change w l = 0
  omega

theorem regular_shiftedSignMatrix_commutes (h : Avoiding A)
    (hzero : ∀ i, dev A i = 0) :
    Commute (shiftedSignMatrix A) (deficitMatrix A) := by
  show shiftedSignMatrix A * deficitMatrix A = deficitMatrix A * shiftedSignMatrix A
  apply sub_eq_zero.mp
  ext i j
  simp [deficit_commutator h, hzero]

theorem regular_shiftedSignMatrix_square (h : Avoiding A)
    (hzero : ∀ i, dev A i = 0) :
    shiftedSignMatrix A * shiftedSignMatrix A =
      (44 : ℤ) • (1 : Matrix V V ℤ) - onesMatrix - (4 : ℤ) • deficitMatrix A := by
  rw [shiftedSignMatrix_square h]
  have hdiag : Matrix.diagonal (fun i => 35 + (3 + 2 * dev A i) ^ 2) =
      (44 : ℤ) • (1 : Matrix V V ℤ) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, zsmul_eq_mul]
    by_cases hij : i = j
    · subst j
      norm_num [hzero, Matrix.diagonal_apply_eq, Matrix.one_apply_eq]
    · simp [Matrix.diagonal_apply_ne _ hij, Matrix.one_apply_ne hij]
  rw [hdiag]

theorem regular_shiftedSignMatrix_trace (hzero : ∀ i, dev A i = 0) :
    (shiftedSignMatrix A).trace = -105 := by
  norm_num [Matrix.trace, Matrix.diag, shiftedSignMatrix_diag, hzero]

theorem regular_shiftedSignMatrix_mulVec_one (h : Avoiding A)
    (hzero : ∀ i, dev A i = 0) :
    (shiftedSignMatrix A).mulVec (fun _ => 1) = fun _ => -1 := by
  simpa [hzero] using shiftedSignMatrix_mulVec_one h

theorem regular_shiftedSignMatrix_square_mulVec (h : Avoiding A)
    (hzero : ∀ i, dev A i = 0) (v : V → ℤ) (hv : ∑ i, v i = 0) :
    ((shiftedSignMatrix A * shiftedSignMatrix A).mulVec v) =
      (4 : ℤ) • (((11 : ℤ) • (1 : Matrix V V ℤ) - deficitMatrix A).mulVec v) := by
  rw [regular_shiftedSignMatrix_square h hzero]
  have hj : onesMatrix.mulVec v = 0 := by
    ext i
    simpa [onesMatrix, Matrix.mulVec, dotProduct] using hv
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    hj, sub_zero, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, smul_sub]
  funext i
  change 44 * v i - 4 * (deficitMatrix A).mulVec v i =
    4 * (11 * v i) - 4 * (deficitMatrix A).mulVec v i
  ring

end LeapsInBounds.Proofs.BookRamsey611
