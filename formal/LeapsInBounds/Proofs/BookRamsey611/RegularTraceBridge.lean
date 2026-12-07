module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Trace

@[expose] public section

/-!
# The regular profile's trace constraint

The next coefficient of a monic polynomial is the sum of those of its
monic irreducible factors, counted with multiplicity. For the characteristic
polynomial, this is the negative of the trace.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open Polynomial UniqueFactorizationMonoid
open scoped Matrix

private theorem sum_int_multiple (s : Multiset ℚ) (a : ℚ)
    (h : ∀ x ∈ s, ∃ z : ℤ, x = a * z) : ∃ z : ℤ, s.sum = a * z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons x s ih =>
    obtain ⟨z, hz⟩ := h x (Multiset.mem_cons_self _ _)
    obtain ⟨w, hw⟩ := ih fun y hy => h y (Multiset.mem_cons_of_mem hy)
    exact ⟨z + w, by rw [Multiset.sum_cons, hz, hw, Int.cast_add, mul_add]⟩

/-- The next coefficient is a multiple of six when each monic irreducible
factor is `X - 6`, `X + 6`, or has next coefficient zero. -/
theorem regular_nextCoeff_of_factors {p : ℚ[X]} (hp : p.Monic)
    (h : ∀ q : ℚ[X], Irreducible q → q.Monic → q ∣ p →
      q = X - C 6 ∨ q = X - C (-6) ∨ q.nextCoeff = 0) :
    ∃ z : ℤ, p.nextCoeff = (6 : ℚ) * z := by
  classical
  let s := normalizedFactors p
  have hfactor (q : ℚ[X]) (hq : q ∈ s) : Irreducible q ∧ q.Monic ∧ q ∣ p :=
    (Polynomial.mem_normalizedFactors_iff hp.ne_zero).mp hq
  have hprod : s.prod = p := by
    simpa [s, hp.leadingCoeff] using leadingCoeff_mul_prod_normalizedFactors p
  have hsum : p.nextCoeff = (s.map nextCoeff).sum := by
    simpa only [Multiset.map_id', hprod] using
      Monic.nextCoeff_multiset_prod s (fun q => q) (fun q hq => (hfactor q hq).2.1)
  rw [hsum]
  apply sum_int_multiple
  intro x hx
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hirr, hmonic, hdvd⟩ := hfactor q hq
  rcases h q hirr hmonic hdvd with rfl | rfl | hzero
  · exact ⟨-1, by simp [nextCoeff_X_sub_C]⟩
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp [hzero]⟩

/-- In an algebraically closed extension, each monic irreducible factor is
the minimal polynomial of one of the roots of the original polynomial. -/
theorem regular_nextCoeff_of_roots {K : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    {p : ℚ[X]} (hp : p.Monic)
    (h : ∀ a : K, aeval a p = 0 →
      a = algebraMap ℚ K 6 ∨ a = algebraMap ℚ K (-6) ∨ (minpoly ℚ a).nextCoeff = 0) :
    ∃ z : ℤ, p.nextCoeff = (6 : ℚ) * z := by
  apply regular_nextCoeff_of_factors hp
  intro q hq hmonic hdvd
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero K q (degree_pos_of_irreducible hq).ne'
  have hap : aeval a p = 0 := by
    obtain ⟨r, hr⟩ := hdvd
    rw [hr, map_mul, ha, zero_mul]
  rw [minpoly.eq_of_irreducible_of_monic hq ha hmonic]
  rcases h a hap with rfl | rfl | hzero
  · exact Or.inl (minpoly.eq_X_sub_C K _)
  · exact Or.inr (Or.inl (minpoly.eq_X_sub_C K _))
  · exact Or.inr (Or.inr hzero)

/-- A rational matrix has trace in `6ℤ` if its roots satisfy the regular
profile's minimal polynomial condition. -/
theorem regular_trace_of_roots {K n : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℚ)
    (h : ∀ a : K, aeval a B.charpoly = 0 →
      a = algebraMap ℚ K 6 ∨ a = algebraMap ℚ K (-6) ∨ (minpoly ℚ a).nextCoeff = 0) :
    ∃ z : ℤ, B.trace = (6 : ℚ) * z := by
  obtain ⟨z, hz⟩ := regular_nextCoeff_of_roots B.charpoly_monic h
  exact ⟨-z, by rw [Matrix.trace_eq_neg_charpoly_nextCoeff, hz, Int.cast_neg, mul_neg]⟩

/-- Each root of the rational characteristic polynomial has an eigenvector after scalar extension. -/
theorem regular_eigenvector_of_root {K n : Type*} [Field K] [Algebra ℚ K]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℚ) (a : K)
    (ha : aeval a B.charpoly = 0) :
    ∃ v : n → K, v ≠ 0 ∧ B.map (algebraMap ℚ K) *ᵥ v = a • v := by
  rw [aeval_def, eval₂_eq_eval_map, ← B.charpoly_map, Matrix.eval_charpoly] at ha
  obtain ⟨v, hv, hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr ha
  rw [Matrix.sub_mulVec, sub_eq_zero] at hzero
  change algebraMap K (Matrix n n K) a *ᵥ v = _ at hzero
  rw [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec] at hzero
  exact ⟨v, hv, hzero.symm⟩

/-- The trace criterion expressed using eigenvectors over the extension field. -/
theorem regular_trace_of_eigenvectors {K n : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    [Fintype n] [DecidableEq n] (B : Matrix n n ℚ)
    (h : ∀ (a : K) (v : n → K), v ≠ 0 → B.map (algebraMap ℚ K) *ᵥ v = a • v →
      a = algebraMap ℚ K 6 ∨ a = algebraMap ℚ K (-6) ∨ (minpoly ℚ a).nextCoeff = 0) :
    ∃ z : ℤ, B.trace = (6 : ℚ) * z := by
  apply regular_trace_of_roots (K := K) B
  intro a ha
  obtain ⟨v, hv, heigen⟩ := regular_eigenvector_of_root B a ha
  exact h a v hv heigen

/-- The trace criterion for an endomorphism expressed in a finite basis. -/
theorem regular_endomorphism_trace_of_roots {K M n : Type*} [Field K] [Algebra ℚ K] [IsAlgClosed K]
    [AddCommGroup M] [Module ℚ M] [Fintype n] [DecidableEq n]
    (b : Module.Basis n ℚ M) (T : Module.End ℚ M)
    (h : ∀ a : K, aeval a (LinearMap.toMatrix b b T).charpoly = 0 →
      a = algebraMap ℚ K 6 ∨ a = algebraMap ℚ K (-6) ∨ (minpoly ℚ a).nextCoeff = 0) :
    ∃ z : ℤ, LinearMap.trace ℚ M T = (6 : ℚ) * z := by
  rw [LinearMap.trace_eq_matrix_trace ℚ b]
  exact regular_trace_of_roots _ h

end LeapsInBounds.Proofs.BookRamsey611
