module

public import LeapsInBounds.Proofs.BookRamsey611.BookRamsey611
public import Mathlib.Data.Matrix.Mul

@[expose] public section

/-!
# Matrix identities for the degree-profile reduction

The signed adjacency matrix gives the square and commutator identities.
Bounding the off-diagonal terms of the commutator yields the pair deficit bound.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

/-- `S` is zero on the diagonal, `-1` on red pairs and `1` on blue pairs. -/
def signMatrix (A : V → V → ℤ) : Matrix V V ℤ :=
  Matrix.of fun i j => if i = j then 0 else 1 - 2 * A i j

/-- The signed adjacency matrix with diagonal `-3 - 2xᵢ`. -/
def shiftedSignMatrix (A : V → V → ℤ) : Matrix V V ℤ :=
  signMatrix A - Matrix.diagonal (fun i => 3 + 2 * dev A i)

def onesMatrix : Matrix V V ℤ := Matrix.of fun _ _ => 1

def deficitMatrix (A : V → V → ℤ) : Matrix V V ℤ := Matrix.of (deficit A)

private theorem smul_deficitMatrix_apply (a : ℤ) (A : V → V → ℤ) (i j : V) :
    (a • deficitMatrix A) i j = a * deficit A i j := by
  rw [Matrix.smul_apply, zsmul_eq_mul]
  rfl

theorem signMatrix_diag (A : V → V → ℤ) (i : V) : signMatrix A i i = 0 := by
  simp [signMatrix]

theorem signMatrix_offdiag (A : V → V → ℤ) {i j : V} (hne : i ≠ j) :
    signMatrix A i j = 1 - 2 * A i j := by
  simp [signMatrix, hne]

theorem shiftedSignMatrix_diag (A : V → V → ℤ) (i : V) :
    shiftedSignMatrix A i i = -(3 + 2 * dev A i) := by
  simp [shiftedSignMatrix, Matrix.sub_apply, signMatrix_diag]

theorem shiftedSignMatrix_offdiag (A : V → V → ℤ) {i j : V} (hne : i ≠ j) :
    shiftedSignMatrix A i j = signMatrix A i j := by
  simp [shiftedSignMatrix, Matrix.sub_apply, Matrix.diagonal_apply_ne _ hne]

theorem shiftedSignMatrix_symm (h : Avoiding A) (i j : V) :
    shiftedSignMatrix A i j = shiftedSignMatrix A j i := by
  by_cases he : i = j
  · subst j
    rfl
  rw [shiftedSignMatrix_offdiag A he, shiftedSignMatrix_offdiag A (Ne.symm he),
    signMatrix_offdiag A he, signMatrix_offdiag A (Ne.symm he), h.symm i j]

theorem shiftedSignMatrix_row_sum (h : Avoiding A) (i : V) :
    (∑ j, shiftedSignMatrix A i j) = -1 - 4 * dev A i := by
  have hentry (j : V) : shiftedSignMatrix A i j =
      1 - 2 * A i j - (if i = j then 4 + 2 * dev A i else 0) := by
    by_cases he : i = j
    · subst j
      rw [shiftedSignMatrix_diag, h.loopless, ite_eq_left rfl]
      ring
    · rw [shiftedSignMatrix_offdiag A he, signMatrix_offdiag A he, ite_eq_right he, sub_zero]
  simp only [hentry, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum : (∑ j, A i j) = deg A i := rfl
  rw [hsum]
  simp [dev]
  ring

/-- The row identity in (2), expressed as a matrix-vector product. -/
theorem shiftedSignMatrix_mulVec_one (h : Avoiding A) :
    (shiftedSignMatrix A).mulVec (fun _ => 1) = fun i => -1 - 4 * dev A i := by
  funext i
  simpa [Matrix.mulVec, dotProduct] using shiftedSignMatrix_row_sum h i

private theorem signMatrix_mul_self_diag (h : Avoiding A) (i : V) :
    (signMatrix A * signMatrix A) i i = 34 := by
  rw [Matrix.mul_apply]
  have hentry (k : V) : signMatrix A i k * signMatrix A k i = if k = i then 0 else 1 := by
    by_cases he : k = i
    · subst k
      simp [signMatrix_diag]
    · rw [signMatrix_offdiag A (Ne.symm he), signMatrix_offdiag A he, h.symm k i,
        ite_eq_right he]
      rcases h.binary i k with hb | hb <;> norm_num [hb]
  calc
    (∑ k, signMatrix A i k * signMatrix A k i) = ∑ k, (1 - if k = i then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro k _
      by_cases he : k = i <;> simp [hentry, he]
    _ = 34 := by simp [Finset.sum_sub_distrib]

private theorem signMatrix_mul_self_offdiag (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    (signMatrix A * signMatrix A) i j =
      -1 + (6 + 2 * (dev A i + dev A j)) * signMatrix A i j - 4 * deficit A i j := by
  have hentry (k : V) : signMatrix A i k * signMatrix A k j =
      1 - 2 * A i k - 2 * A k j + 4 * (A i k * A k j) -
      (if k = i then 1 - 2 * A i j else 0) - (if k = j then 1 - 2 * A i j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [hne, signMatrix_diag, h.loopless]
    · by_cases hj : k = j
      · subst k
        simp [Ne.symm hne, signMatrix_diag, h.loopless]
      · rw [signMatrix_offdiag A (Ne.symm hi), signMatrix_offdiag A hj,
          ite_eq_right hi, ite_eq_right hj]
        ring
  have hsum : (∑ k, A k j) = deg A j :=
    Finset.sum_congr rfl (fun k _ => h.symm k j)
  calc
    (signMatrix A * signMatrix A) i j =
        33 - 2 * (deg A i + deg A j - 2 * A i j) + 4 * common A i j := by
      rw [Matrix.mul_apply]
      simp only [hentry, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum, show (∑ k, A i k) = deg A i from rfl,
        show (∑ k, A i k * A k j) = common A i j from rfl]
      simp
      ring
    _ = _ := by
      rw [signMatrix_offdiag A hne]
      rcases h.binary i j with hb | hr
      · rw [blue_pair_red_common i j hne hb, hb]
        unfold dev
        ring
      · rw [red_common h i j hr, hr]
        unfold dev
        ring

/-- The square identity in (2). -/
theorem shiftedSignMatrix_square (h : Avoiding A) :
    shiftedSignMatrix A * shiftedSignMatrix A =
      Matrix.diagonal (fun i => 35 + (3 + 2 * dev A i) ^ 2) - onesMatrix -
        (4 : ℤ) • deficitMatrix A := by
  ext i j
  simp only [shiftedSignMatrix, sub_mul, mul_sub, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul, smul_deficitMatrix_apply, onesMatrix, Matrix.of_apply]
  by_cases he : i = j
  · subst j
    simp only [Matrix.diagonal_apply_eq, signMatrix_diag, signMatrix_mul_self_diag h,
      deficit_diag h, mul_zero, zero_mul, sub_zero]
    ring
  · simp only [Matrix.diagonal_apply_ne _ he, signMatrix_mul_self_offdiag h he]
    ring

private theorem shiftedSignMatrix_ones_commutator (h : Avoiding A) (i j : V) :
    (shiftedSignMatrix A * onesMatrix) i j - (onesMatrix * shiftedSignMatrix A) i j =
      -4 * (dev A i - dev A j) := by
  simp only [Matrix.mul_apply, onesMatrix, Matrix.of_apply, mul_one, one_mul]
  have hcol : (∑ k, shiftedSignMatrix A k j) = ∑ k, shiftedSignMatrix A j k :=
    Finset.sum_congr rfl (fun k _ => shiftedSignMatrix_symm h k j)
  rw [hcol, shiftedSignMatrix_row_sum h i, shiftedSignMatrix_row_sum h j]
  ring

/-- The `ij` entry of the commutator `[M, D]` in (4). -/
theorem deficit_commutator (h : Avoiding A) (i j : V) :
    (shiftedSignMatrix A * deficitMatrix A - deficitMatrix A * shiftedSignMatrix A) i j =
      (dev A i - dev A j) * (1 - (3 + dev A i + dev A j) * signMatrix A i j) := by
  let M := shiftedSignMatrix A
  let D := deficitMatrix A
  let diagonalEntry := fun i => 35 + (3 + 2 * dev A i) ^ 2
  let K := Matrix.diagonal diagonalEntry
  have hsquare : M * M = K - onesMatrix - (4 : ℤ) • D := shiftedSignMatrix_square h
  have hcomm : M * (K - onesMatrix - (4 : ℤ) • D) = (K - onesMatrix - (4 : ℤ) • D) * M := by
    rw [← hsquare, mul_assoc]
  have hentry := congrArg (fun N : Matrix V V ℤ => N i j) hcomm
  change (M * (K - onesMatrix - (4 : ℤ) • D)) i j =
    ((K - onesMatrix - (4 : ℤ) • D) * M) i j at hentry
  simp only [mul_sub, sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.sub_apply,
    Matrix.smul_apply, K, Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
  simp only [zsmul_eq_mul] at hentry
  have hones : (M * onesMatrix) i j - (onesMatrix * M) i j = -4 * (dev A i - dev A j) :=
    shiftedSignMatrix_ones_commutator h i j
  have hscaled : 4 * ((M * D) i j - (D * M) i j) =
      M i j * (diagonalEntry j - diagonalEntry i) + 4 * (dev A i - dev A j) := by
    linear_combination -hentry - hones
  have hfactor :
      M i j * (diagonalEntry j - diagonalEntry i) + 4 * (dev A i - dev A j) =
        4 * ((dev A i - dev A j) * (1 - (3 + dev A i + dev A j) * signMatrix A i j)) := by
    by_cases he : i = j
    · subst j
      simp
    · rw [show M i j = signMatrix A i j from shiftedSignMatrix_offdiag A he]
      dsimp only [diagonalEntry]
      ring
  rw [hfactor] at hscaled
  change (M * D - D * M) i j = _
  rw [Matrix.sub_apply]
  omega

private theorem sum_split_pair (f : V → ℤ) {i j : V} (hne : i ≠ j) :
    (∑ k, f k) = (∑ k ∈ (Finset.univ.erase i).erase j, f k) + f j + f i := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩
  rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]

private theorem shiftedSignMatrix_abs_offdiag (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    |shiftedSignMatrix A i j| = 1 := by
  rw [shiftedSignMatrix_offdiag A hne, signMatrix_offdiag A hne]
  rcases h.binary i j with hb | hr
  · norm_num [hb]
  · norm_num [hr]

/-- The pair deficit inequality in (5). -/
theorem pair_deficit_bound (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    2 * deficit A i j +
        |(dev A i - dev A j) * (1 - (3 + dev A i + dev A j) * signMatrix A i j +
          2 * deficit A i j)| ≤
      rowDeficit A i + rowDeficit A j := by
  let remaining := (Finset.univ.erase i).erase j
  let M := shiftedSignMatrix A
  let term (k : V) := M i k * deficit A k j - deficit A i k * M k j
  have hcomm := deficit_commutator h i j
  simp only [Matrix.sub_apply, Matrix.mul_apply, deficitMatrix, Matrix.of_apply,
    ← Finset.sum_sub_distrib] at hcomm
  change (∑ k, term k) = _ at hcomm
  have hi : term i = -(3 + 2 * dev A i) * deficit A i j := by
    simp [term, M, shiftedSignMatrix_diag, deficit_diag h]
  have hj : term j = deficit A i j * (3 + 2 * dev A j) := by
    simp only [term, M, shiftedSignMatrix_diag, deficit_diag h, mul_zero, zero_sub]
    ring
  rw [sum_split_pair term hne, hi, hj] at hcomm
  have hremaining : (∑ k ∈ remaining, term k) =
      (dev A i - dev A j) * (1 - (3 + dev A i + dev A j) * signMatrix A i j +
        2 * deficit A i j) := by
    change (∑ k ∈ remaining, term k) + _ + _ = _ at hcomm
    linear_combination hcomm
  have hterm (k : V) (hk : k ∈ remaining) : |term k| ≤ deficit A k j + deficit A i k := by
    have hki := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
    have hkj := (Finset.mem_erase.mp hk).1
    calc
      |term k| ≤ |M i k * deficit A k j| + |deficit A i k * M k j| := by
        simpa only [term, sub_eq_add_neg, abs_neg] using
          (abs_add_le (M i k * deficit A k j) (-(deficit A i k * M k j)))
      _ = deficit A k j + deficit A i k := by
        simp only [abs_mul, abs_of_nonneg (deficit_nonnegative h k j),
          abs_of_nonneg (deficit_nonnegative h i k), M,
          shiftedSignMatrix_abs_offdiag h (Ne.symm hki), shiftedSignMatrix_abs_offdiag h hkj,
          one_mul, mul_one]
  have hbound := (Finset.abs_sum_le_sum_abs term remaining).trans (Finset.sum_le_sum hterm)
  have hrows : (∑ k, (deficit A k j + deficit A i k)) =
      rowDeficit A i + rowDeficit A j := by
    rw [Finset.sum_add_distrib]
    have hcol : (∑ k, deficit A k j) = rowDeficit A j :=
      Finset.sum_congr rfl (fun k _ => deficit_symm h.symm k j)
    rw [hcol, add_comm]
    rfl
  have hsum := sum_split_pair (fun k => deficit A k j + deficit A i k) hne
  simp only [hrows, deficit_diag h, add_zero, zero_add] at hsum
  change _ = (∑ k ∈ remaining, (deficit A k j + deficit A i k)) + _ + _ at hsum
  rw [hremaining] at hbound
  omega

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.shiftedSignMatrix_mulVec_one
#print axioms LeapsInBounds.Proofs.BookRamsey611.shiftedSignMatrix_square
#print axioms LeapsInBounds.Proofs.BookRamsey611.deficit_commutator
#print axioms LeapsInBounds.Proofs.BookRamsey611.pair_deficit_bound
