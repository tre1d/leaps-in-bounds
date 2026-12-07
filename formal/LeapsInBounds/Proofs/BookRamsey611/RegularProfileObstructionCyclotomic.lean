module

public import LeapsInBounds.Proofs.BookRamsey611.RegularProfileObstructionNorms
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

@[expose] public section

/-!
# Interpreting the checked cyclotomic coefficients

The formal polynomial associated to each certificate is the corresponding
cyclotomic polynomial. This follows by cancellation from the checked
divisor-product identities, since all proper divisors are smaller.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open Polynomial

noncomputable def regularCoefficientPolynomial : List Int → ℤ[X]
  | [] => 0
  | a :: as => C a + X * regularCoefficientPolynomial as

private theorem coefficientPolynomial_add (as bs : List Int) :
    regularCoefficientPolynomial (regularAddCoefficients as bs) =
      regularCoefficientPolynomial as + regularCoefficientPolynomial bs := by
  induction as generalizing bs with
  | nil => simp [regularAddCoefficients, regularCoefficientPolynomial]
  | cons a as ih =>
    cases bs with
    | nil => simp [regularAddCoefficients, regularCoefficientPolynomial]
    | cons b bs =>
      simp only [regularAddCoefficients, regularCoefficientPolynomial, map_add, ih]
      ring

private theorem coefficientPolynomial_scalar (a : Int) (bs : List Int) :
    regularCoefficientPolynomial (bs.map (a * ·)) = C a * regularCoefficientPolynomial bs := by
  induction bs with
  | nil => simp [regularCoefficientPolynomial]
  | cons b bs ih =>
    simp only [List.map_cons, regularCoefficientPolynomial, map_mul, ih]
    ring

private theorem coefficientPolynomial_mul (as bs : List Int) :
    regularCoefficientPolynomial (regularMulCoefficients as bs) =
      regularCoefficientPolynomial as * regularCoefficientPolynomial bs := by
  induction as with
  | nil => simp [regularMulCoefficients, regularCoefficientPolynomial]
  | cons a as ih =>
    rw [regularMulCoefficients, coefficientPolynomial_add, coefficientPolynomial_scalar]
    simp only [regularCoefficientPolynomial, map_zero, zero_add, ih]
    ring

private theorem coefficientPolynomial_product (ds : List Nat) (as : List Int) :
    regularCoefficientPolynomial
      (ds.foldl (fun p d => regularMulCoefficients p (regularCyclotomicCoefficients d)) as) =
        regularCoefficientPolynomial as *
          (ds.map (fun d => regularCoefficientPolynomial (regularCyclotomicCoefficients d))).prod :=
  by
    induction ds generalizing as with
    | nil => simp
    | cons d ds ih => simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih,
      coefficientPolynomial_mul, mul_assoc]

private theorem coefficientPolynomial_monomial (n : Nat) :
    regularCoefficientPolynomial (List.replicate n 0 ++ [1]) = X ^ n := by
  induction n with
  | zero => simp [regularCoefficientPolynomial]
  | succ n ih =>
    simp [List.replicate_succ, regularCoefficientPolynomial, ih, pow_succ']

private theorem coefficientPolynomial_divisor_product {n : Nat} (hpos : 0 < n) (hhi : n ≤ 70) :
    ∏ d ∈ n.divisors, regularCoefficientPolynomial (regularCyclotomicCoefficients d) =
      X ^ n - 1 := by
  let ds := (List.range' 1 n).filter (fun d => n % d == 0)
  let f d := regularCoefficientPolynomial (regularCyclotomicCoefficients d)
  have hds : ds.toFinset = n.divisors := by
    ext d
    simp only [ds, List.mem_toFinset, List.mem_filter, List.mem_range'_1, beq_iff_eq,
      Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero]
    exact ⟨fun h => ⟨h.2, hpos.ne'⟩, fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 hpos,
      by have := Nat.le_of_dvd hpos hd.1; omega⟩, hd.1⟩⟩
  have hnodup : ds.Nodup := (List.nodup_range' 1).filter _
  have hlist := regularCyclotomic_product ⟨n - 1, by omega⟩
  have hn : n - 1 + 1 = n := by omega
  change regularCyclotomicProduct (n - 1 + 1) = [-1] ++ List.replicate (n - 1) 0 ++ [1] at hlist
  rw [hn] at hlist
  have hpoly := congrArg regularCoefficientPolynomial hlist
  rw [← hds, List.prod_toFinset f hnodup]
  change (ds.map f).prod = _
  change regularCoefficientPolynomial (ds.foldl
    (fun p d => regularMulCoefficients p (regularCyclotomicCoefficients d)) [1]) = _ at hpoly
  rw [coefficientPolynomial_product] at hpoly
  have hrhs : regularCoefficientPolynomial ([-1] ++ List.replicate (n - 1) 0 ++ [1]) =
      X ^ n - 1 := by
    simp only [List.cons_append, List.nil_append, regularCoefficientPolynomial]
    rw [coefficientPolynomial_monomial, ← pow_succ', hn]
    simp [sub_eq_add_neg, add_comm]
  rw [hrhs] at hpoly
  simpa [f, regularCoefficientPolynomial] using hpoly

/-- Every checked list represents the corresponding Mathlib cyclotomic polynomial. -/
theorem regularCyclotomic_polynomial {n : Nat} (hpos : 0 < n) (hhi : n ≤ 70) :
    regularCoefficientPolynomial (regularCyclotomicCoefficients n) = cyclotomic n ℤ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := (coefficientPolynomial_divisor_product hpos hhi).trans
      (prod_cyclotomic_eq_X_pow_sub_one hpos ℤ).symm
    simp only [← Nat.cons_self_properDivisors hpos.ne', Finset.prod_cons] at h
    have hproper : ∏ d ∈ n.properDivisors,
        regularCoefficientPolynomial (regularCyclotomicCoefficients d) =
        ∏ d ∈ n.properDivisors, cyclotomic d ℤ := by
      apply Finset.prod_congr rfl
      intro d hd
      have hlt := (Nat.mem_properDivisors.mp hd).2
      exact ih d hlt (Nat.pos_of_mem_properDivisors hd) (hlt.le.trans hhi)
    rw [hproper] at h
    exact mul_right_cancel₀ (Finset.prod_ne_zero_iff.mpr fun d _ => cyclotomic_ne_zero d ℤ) h

private theorem coefficientPolynomial_coeff (as : List Int) (i : Nat) :
    (regularCoefficientPolynomial as).coeff i = as[i]?.getD 0 := by
  induction as generalizing i with
  | nil => simp [regularCoefficientPolynomial]
  | cons a as ih =>
    cases i with
    | zero => simp [regularCoefficientPolynomial]
    | succ i =>
      rw [regularCoefficientPolynomial, coeff_add, coeff_C, ite_eq_right (Nat.succ_ne_zero i),
        coeff_X_mul, zero_add, ih]
      rfl

private theorem coefficientPolynomial_monic_degree (as : List Int) (s : Nat)
    (hlen : as.length = s + 1) (hlead : as[s]? = some 1) :
    (regularCoefficientPolynomial as).Monic ∧ (regularCoefficientPolynomial as).natDegree = s := by
  have hdeg : (regularCoefficientPolynomial as).natDegree ≤ s := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [coefficientPolynomial_coeff, List.getElem?_eq_none_iff.mpr (by omega)]
    rfl
  have hcoeff : (regularCoefficientPolynomial as).coeff s = 1 := by
    simp [coefficientPolynomial_coeff, hlead]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hdeg hcoeff,
    natDegree_eq_of_le_of_coeff_ne_zero hdeg (by rw [hcoeff]; decide)⟩

private theorem coefficientPolynomial_eval (x : Int) (as : List Int) :
    (regularCoefficientPolynomial as).eval x = regularHorner x as := by
  induction as with
  | nil => simp [regularCoefficientPolynomial, regularHorner]
  | cons a as ih =>
    simp [regularCoefficientPolynomial, regularHorner, ih]

private theorem coefficientPolynomial_monomial' (a : Int) (s : Nat) :
    regularCoefficientPolynomial (List.replicate s 0 ++ [a]) = C a * X ^ s := by
  induction s with
  | zero => simp [regularCoefficientPolynomial]
  | succ s ih =>
    simp only [List.replicate_succ, List.cons_append, regularCoefficientPolynomial, map_zero,
      zero_add, ih, pow_succ']
    ring

private theorem coefficientPolynomial_transform_eval {K : Type*} [Field K] (z : K)
    (hz : z ≠ 0) (as : List Int) :
    aeval z (regularCoefficientPolynomial (regularHomogeneousTransform as)) =
      z ^ (as.length - 1) * aeval (z + z⁻¹) (regularCoefficientPolynomial as) := by
  induction as with
  | nil => simp [regularCoefficientPolynomial, regularHomogeneousTransform]
  | cons a as ih =>
    cases as with
    | nil => simp [regularCoefficientPolynomial, regularHomogeneousTransform]
    | cons b bs =>
      have hlen : (a :: b :: bs).length - 1 = bs.length + 1 := by simp
      have hlen' : (b :: bs).length - 1 = bs.length := by simp
      have hzmul : (z ^ 2 + 1) = z * (z + z⁻¹) := by
        rw [mul_add, mul_inv_cancel₀ hz, pow_two]
      have hquadratic : regularCoefficientPolynomial [1, 0, 1] = (X ^ 2 + 1 : ℤ[X]) := by
        norm_num [regularCoefficientPolynomial, pow_two, add_comm]
      rw [regularHomogeneousTransform, coefficientPolynomial_add, coefficientPolynomial_monomial',
        coefficientPolynomial_mul, hquadratic, map_add, map_mul, map_mul, map_pow, aeval_C,
        aeval_X, map_add, map_pow, aeval_X, map_one, hzmul, ih, hlen, hlen']
      rw [show regularCoefficientPolynomial (a :: b :: bs) =
        C a + X * regularCoefficientPolynomial (b :: bs) from rfl,
        map_add, aeval_C, map_mul, aeval_X, pow_succ']
      ring

/-- Candidate minimal polynomial of `z + z⁻¹` at a primitive root of order `n ≥ 3`. -/
noncomputable def regularRealCyclotomicPolynomial (n : Nat) : ℚ[X] :=
  (regularCoefficientPolynomial (regularRealCyclotomicCoefficients n)).map (Int.castRingHom ℚ)

theorem regularRealCyclotomic_polynomial_degree {n : Nat} (hlo : 3 ≤ n) (hhi : n ≤ 70) :
    let s := (regularCyclotomicCoefficients n).length / 2
    (regularRealCyclotomicPolynomial n).Monic ∧
      (regularRealCyclotomicPolynomial n).natDegree = s ∧ (cyclotomic n ℚ).natDegree = 2 * s := by
  obtain ⟨_, hc, hcl, hp, hpl, _⟩ := regularRealCyclotomic_certificate hlo hhi
  have ⟨hpm, hpd⟩ := coefficientPolynomial_monic_degree _ _ hp hpl
  have ⟨hcm, hcd⟩ := coefficientPolynomial_monic_degree _ _ hc hcl
  refine ⟨hpm.map _, ?_, ?_⟩
  · simpa only [regularRealCyclotomicPolynomial, hpm.natDegree_map] using hpd
  · rw [← map_cyclotomic_int, ← regularCyclotomic_polynomial (by omega) hhi, hcm.natDegree_map]
    exact hcd

theorem regularRealCyclotomic_polynomial_eval {n : Nat} (hlo : 3 ≤ n) (hhi : n ≤ 70) :
    (regularRealCyclotomicPolynomial n).eval 11 = (regularNorm n : ℚ) := by
  obtain ⟨_, _, _, _, _, hev⟩ := regularRealCyclotomic_certificate hlo hhi
  change ((regularCoefficientPolynomial (regularRealCyclotomicCoefficients n)).map
    (Int.castRingHom ℚ)).eval ((11 : ℤ) : ℚ) = (regularNorm n : ℚ)
  rw [eval_intCast_map, coefficientPolynomial_eval]
  change (Int.castRingHom ℚ) (regularHorner 11 (regularRealCyclotomicCoefficients n)) = _
  rw [hev]
  rfl

theorem regularRealCyclotomic_polynomial_root {K : Type*} [Field K] [Algebra ℚ K] {n : Nat}
    (hlo : 3 ≤ n) (hhi : n ≤ 70) {z : K} (hz : IsPrimitiveRoot z n) :
    aeval (z + z⁻¹) (regularRealCyclotomicPolynomial n) = 0 := by
  have hpos : 0 < n := by omega
  have hzne : z ≠ 0 := by
    intro he
    have h := hz.pow_eq_one
    rw [he, zero_pow hpos.ne'] at h
    exact zero_ne_one h
  obtain ⟨htr, _, _, _, _, _⟩ := regularRealCyclotomic_certificate hlo hhi
  have he := coefficientPolynomial_transform_eval z hzne (regularRealCyclotomicCoefficients n)
  rw [htr, regularCyclotomic_polynomial hpos hhi] at he
  have hc : aeval z (cyclotomic n ℤ) = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, show algebraMap ℤ K = Int.castRingHom K by ext; simp,
      map_cyclotomic_int]
    exact hz.isRoot_cyclotomic hpos
  have hroot := (mul_eq_zero.mp (he.symm.trans hc)).resolve_left (pow_ne_zero _ hzne)
  rw [regularRealCyclotomicPolynomial, show Int.castRingHom ℚ = algebraMap ℤ ℚ by ext; simp,
    aeval_map_algebraMap]
  exact hroot

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.regularCyclotomic_polynomial
#print axioms LeapsInBounds.Proofs.BookRamsey611.regularRealCyclotomic_polynomial_root
