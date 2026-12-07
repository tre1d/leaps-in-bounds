module

public import LeapsInBounds.Proofs.BookRamsey611.RegularProfileObstructionArcs
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

@[expose] public section

/-!
# Eigenvalues of the regular deficit matrix

Along the orbit of an arc, the values of an eigenvector satisfy a second-order
recurrence. A nonzero periodic solution forces both characteristic roots to
be roots of unity of order dividing the orbit period.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open Function Polynomial

variable {A : V → V → ℤ}

private theorem recurrence_root_periodic {K : Type*} [Field K] (a : Nat → K)
    {n : Nat} {μ z : K} (ha : a 0 ≠ 0) (han : a n = a 0) (han₁ : a (n + 1) = a 1)
    (hrec : ∀ j, a (j + 2) = μ * a (j + 1) - a j)
    (hz : z ^ 2 - μ * z + 1 = 0) : z ^ n = 1 := by
  let w := μ - z
  let b j := a (j + 1) - z * a j
  have hzw : z * w = 1 := by
    dsimp [w]
    linear_combination -hz
  have hb (j : Nat) : b (j + 1) = w * b j := by
    dsimp only [b, w]
    rw [hrec j]
    linear_combination -(a j) * hz
  have hpow (j : Nat) : b j = w ^ j * b 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [hb, ih, pow_succ']; ring
  by_cases hb0 : b 0 = 0
  · have hapow (j : Nat) : a j = z ^ j * a 0 := by
      induction j with
      | zero => simp
      | succ j ih =>
        have hbj : a (j + 1) - z * a j = 0 := by
          change b j = 0
          rw [hpow j, hb0, mul_zero]
        rw [sub_eq_zero.mp hbj, ih, pow_succ']
        ring
    have h := (hapow n).symm.trans han
    exact mul_right_cancel₀ ha (h.trans (one_mul _).symm)
  · have hbn : b n = b 0 := by simp [b, han, han₁]
    have he := (hpow n).symm.trans hbn
    have hwn : w ^ n = 1 := mul_right_cancel₀ hb0 (he.trans (one_mul _).symm)
    calc
      z ^ n = z ^ n * w ^ n := by rw [hwn, mul_one]
      _ = 1 := by rw [← mul_pow, hzw, one_pow]

/-- Every eigenvalue of the deficit matrix is either two or the sum of a
primitive root of unity of order at most seventy and its inverse. -/
theorem regular_deficit_eigenvalue {K : Type*} [Field K] [IsAlgClosed K] (h : Avoiding A)
    (hzero : ∀ i, dev A i = 0) {μ : K} {v : V → K} (hv0 : v ≠ 0)
    (hv : ((deficitMatrix A).map (Int.cast : ℤ → K)).mulVec v = μ • v) :
    μ = 2 ∨ ∃ n : Nat, 2 ≤ n ∧ n ≤ 70 ∧
      ∃ z : K, IsPrimitiveRoot z n ∧ μ = z + z⁻¹ := by
  classical
  by_cases htwo : μ = 2
  · exact Or.inl htwo
  right
  have hvx : ∃ i, v i ≠ 0 := by
    by_contra! hvanish
    exact hv0 (funext hvanish)
  obtain ⟨i, hi⟩ := hvx
  obtain ⟨e, he⟩ := RegularDeficitArc.head_surjective h hzero i
  let f := RegularDeficitArc.shift h hzero
  let a (j : Nat) := v ((f : RegularDeficitArc A → RegularDeficitArc A)^[j] e).head
  have ha0 : a 0 ≠ 0 := by simpa [a, he] using hi
  obtain ⟨n, hnlo, hnhi, hper⟩ := RegularDeficitArc.shift_period h hzero e
  change IsPeriodicPt (f : RegularDeficitArc A → RegularDeficitArc A) n e at hper
  have ha₀ : a n = a 0 := by
    change (f : RegularDeficitArc A → RegularDeficitArc A)^[n] e = e at hper
    simp [a, hper]
  have ha₁ : a (n + 1) = a 1 := by
    have hper' := hper.apply
    change (f : RegularDeficitArc A → RegularDeficitArc A)^[n] (f e) = f e at hper'
    simp [a, Function.iterate_succ_apply, hper']
  have hrec (j : Nat) : a (j + 2) = μ * a (j + 1) - a j := by
    let e' := (f : RegularDeficitArc A → RegularDeficitArc A)^[j] e
    have hm := congrFun hv (f e').head
    rw [RegularDeficitArc.deficit_mulVec_head h hzero] at hm
    change v (f (f e')).head + v (f.symm (f e')).head = μ * v (f e').head at hm
    rw [Equiv.symm_apply_apply] at hm
    simpa [a, e', Function.iterate_succ_apply'] using eq_sub_of_add_eq hm
  let p : K[X] := X ^ 2 - C μ * X + 1
  have hdeg : p.degree ≠ 0 := by
    intro heq
    have hlead : p.coeff 2 = 1 := by
      norm_num [p, coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_one]
    have hzero := coeff_eq_zero_of_degree_lt (show p.degree < 2 by simp [heq])
    exact one_ne_zero (hlead.symm.trans hzero)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero K p hdeg
  have hz' : z ^ 2 - μ * z + 1 = 0 := by simpa [p] using hz
  have hzn := recurrence_root_periodic a ha0 ha₀ ha₁ hrec hz'
  have hdiv := (orderOf_dvd_iff_pow_eq_one (x := z)).mpr hzn
  have hpos := (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hzn⟩).orderOf_pos
  have hz1 : z ≠ 1 := by
    rintro rfl
    simp at hz'
    exact htwo (by linear_combination -hz')
  have ho1 : orderOf z ≠ 1 := mt orderOf_eq_one_iff.mp hz1
  refine ⟨orderOf z, by omega, (Nat.le_of_dvd (by omega) hdiv).trans hnhi, z,
    IsPrimitiveRoot.orderOf z, ?_⟩
  have hzne : z ≠ 0 := by
    rintro rfl
    simp at hz'
  apply (mul_left_cancel₀ hzne)
  rw [mul_add, mul_inv_cancel₀ hzne]
  linear_combination -hz'

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.regular_deficit_eigenvalue
