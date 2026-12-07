module

public import Mathlib.RingTheory.Norm.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open IntermediateField Polynomial

variable {K : Type*} [Field K] [Algebra ℚ K]

theorem simple_norm_sub_gen_eq_eval (μ : K) (hμ : IsIntegral ℚ μ) (t : ℚ) :
    Algebra.norm ℚ (algebraMap ℚ ℚ⟮μ⟯ t - AdjoinSimple.gen ℚ μ) = (minpoly ℚ μ).eval t := by
  let pb := adjoin.powerBasis hμ
  have hg : pb.gen = AdjoinSimple.gen ℚ μ := adjoin.powerBasis_gen hμ
  rw [← hg, Algebra.norm_eq_matrix_det pb.basis, map_sub, AlgHom.commutes]
  change (Matrix.scalar _ t - Algebra.leftMulMatrix pb.basis pb.gen).det = _
  rw [← Matrix.eval_charpoly, charpoly_leftMulMatrix, hg, minpoly_gen]

theorem simple_sub_gen_not_square_of_eval (μ : K) (hμ : IsIntegral ℚ μ) (t : ℚ)
    (hn : ¬ IsSquare ((minpoly ℚ μ).eval t)) :
    ¬ IsSquare (algebraMap ℚ ℚ⟮μ⟯ t - AdjoinSimple.gen ℚ μ) := by
  rintro ⟨s, hs⟩
  apply hn
  refine ⟨Algebra.norm ℚ s, ?_⟩
  rw [← simple_norm_sub_gen_eq_eval μ hμ t, hs, map_mul]

#print axioms simple_sub_gen_not_square_of_eval

end LeapsInBounds.Proofs.BookRamsey611
