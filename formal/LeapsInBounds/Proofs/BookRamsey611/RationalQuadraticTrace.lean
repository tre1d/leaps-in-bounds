module

public import Mathlib.LinearAlgebra.Trace

import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.NormNum.IsSquare

@[expose] public section

/-!
# Trace and dimension of a nonsquare quadratic operator

If an endomorphism squares to a nonsquare scalar, adjoining the scalar's square
root makes the endomorphism a scalar action. Each vector of a basis over the
quadratic field then gives a pair of basis vectors over the original field.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open Polynomial

variable {F M : Type*} [Field F] [AddCommGroup M] [Module F M] [FiniteDimensional F M]

/-- An endomorphism whose square is a nonsquare scalar has trace zero and even dimension. -/
theorem quadratic_trace_zero_and_even (T : Module.End F M) {a : F}
    (ha : ¬ IsSquare a) (hT : ∀ x, T (T x) = a • x) :
    LinearMap.trace F M T = 0 ∧ Even (Module.finrank F M) := by
  classical
  let p : F[X] := X ^ 2 - C a
  have hp : Irreducible p := irreducible_X_pow_sub_C_of_prime Nat.prime_two fun x hx =>
    ha ⟨x, by simpa [pow_two] using hx.symm⟩
  have hmonic : p.Monic := monic_X_pow_sub_C a (by decide)
  have hdegree : p.natDegree = 2 := natDegree_X_pow_sub_C a
  let K := AdjoinRoot p
  let : Fact (Irreducible p) := ⟨hp⟩
  let : Field K := inferInstanceAs (Field (AdjoinRoot p))
  let : Algebra F K := inferInstanceAs (Algebra F (AdjoinRoot p))
  let r : K := AdjoinRoot.root p
  have hr : r ^ 2 = algebraMap F K a := by
    have h := AdjoinRoot.eval₂_root p
    simpa [p, r, sub_eq_zero, ← AdjoinRoot.algebraMap_eq] using h
  have heval : aeval T p = 0 := by
    have hmul : T ^ 2 = algebraMap F (Module.End F M) a := by
      ext x
      exact hT x
    simp [p, hmul]
  have hfactor (q : F[X]) (hq : q ∈ Ideal.span {p}) : aeval T q = 0 := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hq
    rw [map_mul, heval, zero_mul]
  let action : K →+* Module.End F M :=
    Ideal.Quotient.lift (Ideal.span {p}) (aeval T).toRingHom hfactor
  have hmk (q : F[X]) : action (AdjoinRoot.mk p q) = aeval T q := rfl
  let : Module K M := Module.compHom M action
  have hbase (s : F) (x : M) : algebraMap F K s • x = s • x := by
    change (action (algebraMap F K s)) x = s • x
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C, hmk, aeval_C]
    rfl
  let : IsScalarTower F K M := IsScalarTower.of_algebraMap_smul hbase
  let : FiniteDimensional K M := Module.Finite.of_restrictScalars_finite F K M
  have haction (x : M) : T x = r • x := by
    change T x = action (AdjoinRoot.root p) x
    rw [← AdjoinRoot.mk_X, hmk, aeval_X]
  let b : Module.Basis (Fin 2) F K := (AdjoinRoot.powerBasis' hmonic).basis.reindex
    (finCongr hdegree)
  have hb (i : Fin 2) : b i = r ^ (i : ℕ) := by
    rw [Module.Basis.reindex_apply, PowerBasis.basis_eq_pow]
    rfl
  have hb0 : b 0 = 1 := by simpa using hb 0
  have hb1 : b 1 = r := by simpa using hb 1
  let c := Module.finBasis K M
  let basis := b.smulTower c
  constructor
  · rw [LinearMap.trace_eq_matrix_trace F basis, Matrix.trace]
    apply Finset.sum_eq_zero
    intro i _
    rcases i with ⟨i, j⟩
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, basis, Module.Basis.smulTower_repr_mk,
      Module.Basis.smulTower_apply, haction, ← mul_smul, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    fin_cases i
    · change b.repr (r * b 0) 0 = 0
      rw [hb0, mul_one, ← hb1, Module.Basis.repr_self]
      simp
    · change b.repr (r * b 1) 1 = 0
      rw [hb1, ← pow_two, hr]
      rw [← mul_one (algebraMap F K a), ← Algebra.smul_def, ← hb0, map_smul,
        Finsupp.smul_apply, Module.Basis.repr_self]
      simp
  · rw [Module.finrank_eq_card_basis basis, Fintype.card_prod, Fintype.card_fin]
    exact even_two_mul _

/-- The scalar 44 has no rational square root. -/
theorem rational_not_isSquare_44 : ¬ IsSquare (44 : ℚ) := by
  norm_num

/-- A rational endomorphism that squares to 44 times the identity has trace zero
and acts on a space of even dimension. -/
theorem quadratic44_trace_zero_and_even {M : Type*} [AddCommGroup M] [Module ℚ M]
    [FiniteDimensional ℚ M] (T : Module.End ℚ M)
    (hT : ∀ x, T (T x) = (44 : ℚ) • x) :
    LinearMap.trace ℚ M T = 0 ∧ Even (Module.finrank ℚ M) :=
  quadratic_trace_zero_and_even T rational_not_isSquare_44 hT

end LeapsInBounds.Proofs.BookRamsey611
