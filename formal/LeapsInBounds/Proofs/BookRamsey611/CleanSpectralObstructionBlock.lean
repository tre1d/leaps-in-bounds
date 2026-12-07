module

public import LeapsInBounds.Proofs.BookRamsey611.CleanSpectralObstruction
public import LeapsInBounds.Proofs.BookRamsey611.CleanTriangleTraceConstants
public import LeapsInBounds.Proofs.BookRamsey611.RationalQuadraticTrace
public import Mathlib.Data.ZMod.Basic

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

private def cleanRestrict (C : Finset V) : (V → ℚ) →ₗ[ℚ] (C → ℚ) where
  toFun x i := x i.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem extend_restrict_of_mem (C : Finset V) {x : V → ℚ}
    (hx : x ∈ cleanSupportSpace C) : cleanExtend C (cleanRestrict C x) = x := by
  obtain ⟨y, _, rfl⟩ := hx
  funext i
  by_cases hi : i ∈ C <;> simp [cleanExtend, cleanRestrict, hi]

private def cleanPrincipalBlock (A : V → V → ℤ) (C : Finset V) : Matrix C C ℤ :=
  (shiftedSignMatrix A).submatrix Subtype.val Subtype.val

private theorem cleanPrincipalBlock_symm (h : Avoiding A) (C : Finset V) :
    (cleanPrincipalBlock A C).IsSymm := by
  ext i j
  exact shiftedSignMatrix_symm h j.val i.val

private theorem cleanPrincipalBlock_diag (C : Finset V) (hC : C ⊆ cleanVertices A) (i : C) :
    cleanPrincipalBlock A C i i = -3 := by
  change shiftedSignMatrix A i.val i.val = -3
  rw [shiftedSignMatrix_diag, (Finset.mem_filter.mp (hC i.property)).2.1]
  norm_num

private theorem cleanPrincipalBlock_square_diag (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) (i : C) :
    (cleanPrincipalBlock A C * cleanPrincipalBlock A C) i i = (C.card : ℤ) + 8 := by
  have hentry (j : C) : cleanPrincipalBlock A C i j * cleanPrincipalBlock A C j i =
      1 + if j = i then 8 else 0 := by
    by_cases hj : j = i
    · subst j
      rw [cleanPrincipalBlock_diag C hC]
      norm_num
    · have hne : i.val ≠ j.val := fun he => hj (Subtype.ext he.symm)
      change shiftedSignMatrix A i.val j.val * shiftedSignMatrix A j.val i.val = _
      rw [shiftedSignMatrix_symm h j.val i.val, shiftedSignMatrix_offdiag A hne,
        signMatrix_offdiag A hne, ite_eq_right hj]
      rcases h.binary i.val j.val with hzero | hone
      · norm_num [hzero]
      · norm_num [hone]
  rw [Matrix.mul_apply]
  simp [hentry, Finset.sum_add_distrib]

private theorem cleanPrincipalBlock_trace (C : Finset V) (hC : C ⊆ cleanVertices A) :
    (cleanPrincipalBlock A C).trace = -3 * (C.card : ℤ) := by
  simp [Matrix.trace, Matrix.diag, cleanPrincipalBlock_diag C hC, mul_comm]

private theorem cleanPrincipalBlock_square_trace (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) :
    (cleanPrincipalBlock A C * cleanPrincipalBlock A C).trace = (C.card : ℤ) * (C.card + 8) := by
  simp [Matrix.trace, Matrix.diag, cleanPrincipalBlock_square_diag h C hC]

private theorem cleanPrincipalBlock_mulVecLin_restrict (C : Finset V) {x : V → ℚ}
    (hx : x ∈ cleanSupportSpace C) :
    ((cleanPrincipalBlock A C).map (Int.castRingHom ℚ)).mulVecLin (cleanRestrict C x) =
      cleanRestrict C (shiftedSignOperator A x) := by
  have hz (j : V) (hj : j ∉ C) : x j = 0 := by
    have he := congrFun (extend_restrict_of_mem C hx).symm j
    simpa [cleanExtend, hj] using he
  funext i
  change (∑ j : C, (shiftedSignMatrix A i.val j.val : ℚ) * x j.val) =
    ∑ j : V, (shiftedSignMatrix A i.val j : ℚ) * x j
  rw [← Finset.sum_subset (Finset.subset_univ C) (fun j _ hj => by rw [hz j hj, mul_zero])]
  exact Finset.sum_coe_sort C (fun j : V => (shiftedSignMatrix A i.val j : ℚ) * x j)

private def cleanBlockSpace (A : V → V → ℤ) (C : Finset V) : Submodule ℚ (C → ℚ) :=
  (cleanInvariantSupportSpace A C).map (cleanRestrict C)

private theorem cleanBlockSpace_finrank (C : Finset V) :
    Module.finrank ℚ (cleanBlockSpace A C) = Module.finrank ℚ (cleanInvariantSupportSpace A C) := by
  have hinj : Function.Injective ((cleanRestrict C).domRestrict (cleanInvariantSupportSpace A C)) := by
    intro x y heq
    apply Subtype.ext
    have hx : x.val ∈ cleanSupportSpace C := x.property.1
    have hy : y.val ∈ cleanSupportSpace C := y.property.1
    exact (extend_restrict_of_mem C hx).symm.trans
      ((congrArg (cleanExtend C) heq).trans (extend_restrict_of_mem C hy))
  have hd := LinearMap.finrank_range_of_inj hinj
  rwa [LinearMap.range_domRestrict] at hd

private theorem cleanBlockSpace_invariant (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) (y : C → ℚ) (hy : y ∈ cleanBlockSpace A C) :
    ((cleanPrincipalBlock A C).map (Int.castRingHom ℚ)).mulVecLin y ∈ cleanBlockSpace A C := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [cleanPrincipalBlock_mulVecLin_restrict C hx.1]
  exact ⟨_, cleanInvariantSupportSpace_invariant h C hC hx, rfl⟩

private theorem cleanBlockSpace_square44 (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) (y : C → ℚ) (hy : y ∈ cleanBlockSpace A C) :
    let T := ((cleanPrincipalBlock A C).map (Int.castRingHom ℚ)).mulVecLin
    T (T y) = (44 : ℚ) • y := by
  obtain ⟨x, hx, rfl⟩ := hy
  change _ = _
  rw [cleanPrincipalBlock_mulVecLin_restrict C hx.1,
    cleanPrincipalBlock_mulVecLin_restrict C (cleanInvariantSupportSpace_invariant h C hC hx).1,
    (mem_cleanSquareEigenspace _ _).mp (cleanSupportSpace_le_squareEigenspace h C hC hx.1),
    map_smul]

private theorem cleanBlockSpace_ineq (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) :
    let M := (cleanPrincipalBlock A C).map (Int.castRingHom ℚ)
    let k := Module.finrank ℚ (cleanInvariantSupportSpace A C)
    let r := (C.card : ℚ) - k
    let q := (C.card : ℚ) * (C.card + 8) - 44 * k
    Even k ∧ (-3 * (C.card : ℚ)) ^ 2 ≤ r * q ∧
      ((-3 * (C.card : ℚ)) ^ 2 = r * q → r ≠ 0 →
        (r • M - (-3 * (C.card : ℚ)) • 1) * (M * M - (44 : ℚ) • 1) = 0) := by
  dsimp only
  let M := (cleanPrincipalBlock A C).map (Int.castRingHom ℚ)
  let U := cleanBlockSpace A C
  let T := M.mulVecLin.restrict (cleanBlockSpace_invariant h C hC)
  have hs (x : U) : T (T x) = (44 : ℚ) • x :=
    Subtype.ext (cleanBlockSpace_square44 h C hC x x.property)
  obtain ⟨ht, heven⟩ := quadratic44_trace_zero_and_even T hs
  have hM : M.IsSymm := by
    ext i j
    exact congrArg (Int.castRingHom ℚ) ((cleanPrincipalBlock_symm h C).apply i j)
  have hb := symmetric_trace_bound_of_square44 M hM U
    (cleanBlockSpace_invariant h C hC) (cleanBlockSpace_square44 h C hC) ht
  have htrace : M.trace = -3 * (C.card : ℚ) := by
    change ((cleanPrincipalBlock A C).map (Int.castRingHom ℚ)).trace = _
    rw [← AddMonoidHom.map_trace (Int.castRingHom ℚ)]
    change ((cleanPrincipalBlock A C).trace : ℚ) = _
    rw [cleanPrincipalBlock_trace C hC]
    push_cast
    rfl
  have htraceSq : (M * M).trace = (C.card : ℚ) * (C.card + 8) := by
    rw [show M * M = (cleanPrincipalBlock A C * cleanPrincipalBlock A C).map (Int.castRingHom ℚ)
      from (Matrix.map_mul (f := Int.castRingHom ℚ)).symm]
    rw [← AddMonoidHom.map_trace (Int.castRingHom ℚ)]
    change ((cleanPrincipalBlock A C * cleanPrincipalBlock A C).trace : ℚ) = _
    rw [cleanPrincipalBlock_square_trace h C hC]
    push_cast
    rfl
  dsimp only at hb
  rw [htrace, htraceSq, Fintype.card_coe, cleanBlockSpace_finrank C] at hb
  exact ⟨by rwa [cleanBlockSpace_finrank C] at heven, hb.2⟩

private theorem map_int_matrix_smul {K : Type*} [Ring K] (C : Finset V)
    (f : ℤ →+* K) (z : ℤ) (B : Matrix C C ℤ) :
    (z • B).map f = f z • B.map f := by
  apply Matrix.map_smulₛₗ f f
  intro x
  simp [smul_eq_mul]

/-- In the equality case the matrix polynomial reduces modulo 3 to a nonzero
multiple of `M_C² - 44 I`. Its diagonal is `19 - 44`, nonzero modulo 3. -/
private theorem cleanBlockSpace_eleven_poly_impossible (h : Avoiding A) (C : Finset V)
    (hC : C ⊆ cleanVertices A) (hc : C.card = 11)
    (hpoly : ((9 : ℚ) • ((cleanPrincipalBlock A C).map (Int.castRingHom ℚ)) - (-33 : ℚ) • 1) *
      (((cleanPrincipalBlock A C).map (Int.castRingHom ℚ)) *
        ((cleanPrincipalBlock A C).map (Int.castRingHom ℚ)) - (44 : ℚ) • 1) = 0) : False := by
  let B := cleanPrincipalBlock A C
  let f := Int.castRingHom ℚ
  let M := B.map f
  have hscale : (9 : ℚ) • M - (-33 : ℚ) • 1 = (3 : ℚ) • ((3 : ℚ) • M + (11 : ℚ) • 1) := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  change ((9 : ℚ) • M - (-33 : ℚ) • 1) * (M * M - (44 : ℚ) • 1) = 0 at hpoly
  rw [hscale, smul_mul_assoc] at hpoly
  have hr : ((3 : ℚ) • M + (11 : ℚ) • 1) * (M * M - (44 : ℚ) • 1) = 0 := by
    apply (smul_right_injective (Matrix C C ℚ) (show (3 : ℚ) ≠ 0 by norm_num))
    simpa only [smul_zero] using hpoly
  have hint : ((3 : ℤ) • B + (11 : ℤ) • 1) * (B * B - (44 : ℤ) • 1) = 0 := by
    apply Matrix.map_injective (f := f) Int.cast_injective
    simp only [Matrix.map_mul, Matrix.map_add f (map_add f), Matrix.map_sub f (map_sub f),
      Matrix.map_zero f (map_zero f), Matrix.map_one f (map_zero f) (map_one f),
      map_int_matrix_smul, map_ofNat]
    exact hr
  let g := Int.castRingHom (ZMod 3)
  have hmod := congrArg (fun N : Matrix C C ℤ => N.map g) hint
  have h3 : g 3 = 0 := by decide
  have h11 : g 11 = 2 := by decide
  have h44 : g 44 = 2 := by decide
  simp only [Matrix.map_mul, Matrix.map_add g (map_add g), Matrix.map_sub g (map_sub g),
    Matrix.map_zero g (map_zero g), Matrix.map_one g (map_zero g) (map_one g),
    map_int_matrix_smul, h3, h11, h44,
    zero_smul, zero_add, smul_mul_assoc, one_mul] at hmod
  have hmod' : (B * B).map g = (2 : ZMod 3) • 1 := by
    apply sub_eq_zero.mp
    apply (smul_right_injective (Matrix C C (ZMod 3)) (show (2 : ZMod 3) ≠ 0 by decide))
    simpa only [Matrix.map_mul, smul_zero] using hmod
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
  have he := congrFun (congrFun hmod' ⟨i, hi⟩) ⟨i, hi⟩
  change g ((B * B) ⟨i, hi⟩ ⟨i, hi⟩) = _ at he
  rw [show (B * B) ⟨i, hi⟩ ⟨i, hi⟩ = (C.card : ℤ) + 8 from
    cleanPrincipalBlock_square_diag h C hC _, hc] at he
  have h19 : g ((11 : ℕ) + 8 : ℤ) = 1 := by decide
  rw [h19] at he
  exact (by decide : (1 : ZMod 3) ≠ 2) (by simpa using he)

private theorem cleanInvariantSupportSpace_finrank_lt (C : Finset V) (hne : C.Nonempty) :
    Module.finrank ℚ (cleanInvariantSupportSpace A C) < C.card := by
  have hle := Submodule.finrank_mono (inf_le_left : cleanInvariantSupportSpace A C ≤ cleanSupportSpace C)
  rw [cleanSupportSpace_finrank C hne] at hle
  change Module.finrank ℚ (cleanInvariantSupportSpace A C) ≤ C.card - 1 at hle
  have := Finset.card_pos.mpr hne
  omega

theorem cleanSquareEigenspace_finrank_of_eleven (h : Avoiding A)
    (hc : 11 ≤ cleanVertexCount A) : 20 ≤ Module.finrank ℚ (cleanSquareEigenspace A) := by
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq hc
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  let k := Module.finrank ℚ (cleanInvariantSupportSpace A C)
  have hlt : k < 11 := hcard ▸ cleanInvariantSupportSpace_finrank_lt C hne
  obtain ⟨heven, hineq, hpoly⟩ := cleanBlockSpace_ineq h C hC
  change Even k at heven
  rw [hcard] at hineq hpoly
  change (-3 * (11 : ℚ)) ^ 2 ≤ (11 - k) * (11 * (11 + 8) - 44 * k) at hineq
  have hR : 0 ≤ cleanIntersectionResidual 11 k := by
    unfold cleanIntersectionResidual
    have hZ : (-3 * (11 : ℤ)) ^ 2 ≤ (11 - (k : ℤ)) * (11 * (11 + 8) - 44 * (k : ℤ)) := by
      exact_mod_cast hineq
    apply sub_nonneg.mpr
    calc
      _ = (-3 * (11 : ℤ)) ^ 2 := by norm_num
      _ ≤ _ := hZ
      _ = _ := mul_comm _ _
  have hdiv (heq : cleanIntersectionResidual 11 k = 0) : (11 - k) ∣ 33 := by
    have hk : k = 2 := by
      interval_cases k <;> norm_num [cleanIntersectionResidual] at heq
      rfl
    exfalso
    apply cleanBlockSpace_eleven_poly_impossible h C hC hcard
    have hnineq : (-3 * (11 : ℚ)) ^ 2 = (11 - k) * (11 * (11 + 8) - 44 * k) := by
      rw [hk]
      norm_num
    have hnz : (11 : ℚ) - k ≠ 0 := by rw [hk]; norm_num
    have hh := hpoly hnineq hnz
    norm_num [show Module.finrank ℚ (cleanInvariantSupportSpace A C) = 2 from hk] at hh
    simpa [sub_neg_eq_add, neg_smul] using hh
  have hk := clean_intersection_bound_eleven hlt (Nat.even_iff.mp heven) hR hdiv
  have hdim := cleanSquareEigenspace_finrank_bound h C hC hne
  rw [hcard, ← show k = Module.finrank ℚ (cleanInvariantSupportSpace A C) from rfl, hk] at hdim
  omega

theorem cleanSquareEigenspace_finrank_of_thirteen (h : Avoiding A)
    (hc : 13 ≤ cleanVertexCount A) : 22 ≤ Module.finrank ℚ (cleanSquareEigenspace A) := by
  obtain ⟨C, hC, hcard⟩ := Finset.exists_subset_card_eq hc
  have hne : C.Nonempty := Finset.card_pos.mp (by omega)
  let k := Module.finrank ℚ (cleanInvariantSupportSpace A C)
  have hlt : k < 13 := hcard ▸ cleanInvariantSupportSpace_finrank_lt C hne
  obtain ⟨heven, hineq, _⟩ := cleanBlockSpace_ineq h C hC
  change Even k at heven
  rw [hcard] at hineq
  change (-3 * (13 : ℚ)) ^ 2 ≤ (13 - k) * (13 * (13 + 8) - 44 * k) at hineq
  have hR : 0 ≤ cleanIntersectionResidual 13 k := by
    unfold cleanIntersectionResidual
    have hZ : (-3 * (13 : ℤ)) ^ 2 ≤ (13 - (k : ℤ)) * (13 * (13 + 8) - 44 * (k : ℤ)) := by
      exact_mod_cast hineq
    apply sub_nonneg.mpr
    calc
      _ = (-3 * (13 : ℤ)) ^ 2 := by norm_num
      _ ≤ _ := hZ
      _ = _ := mul_comm _ _
  have hk := clean_intersection_bound_thirteen hlt (Nat.even_iff.mp heven) hR
  have hdim := cleanSquareEigenspace_finrank_bound h C hC hne
  rw [hcard, ← show k = Module.finrank ℚ (cleanInvariantSupportSpace A C) from rfl] at hdim
  omega

#print axioms cleanSquareEigenspace_finrank_of_eleven
#print axioms cleanSquareEigenspace_finrank_of_thirteen

end LeapsInBounds.Proofs.BookRamsey611
