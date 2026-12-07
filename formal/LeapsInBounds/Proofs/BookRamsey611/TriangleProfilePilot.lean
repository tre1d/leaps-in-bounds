module

public import LeapsInBounds.Proofs.BookRamsey611.RedPageRestriction
public import LeapsInBounds.Proofs.BookRamsey611.StatePruning

@[expose] public section

/-! # Direct triangle-certificate profile exclusions -/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

private def triangleMultiplicity (q : ℕ) (x : ℤ) : ℕ :=
  if x = -2 then 2 else if x = -1 then q else if x = 0 then 29 else if x = 1 then 4 - q else 0

private def triangleProfile (q : ℕ) : Profile :=
  profileDeviations.map fun x => (x, triangleMultiplicity q x)

def twoNegTwoOneNegOneThreePositiveProfile : Profile :=
  [(-4, 0), (-3, 0), (-2, 2), (-1, 1), (1, 3), (2, 0), (3, 0), (4, 0), (5, 0), (0, 29)]

def twoNegTwoFourPositiveProfile : Profile :=
  [(-4, 0), (-3, 0), (-2, 2), (-1, 0), (1, 4), (2, 0), (3, 0), (4, 0), (5, 0), (0, 29)]

private theorem count_of_multiplicity {count : ℤ → ℕ}
    (hp : profileOf A = profileDeviations.map (fun x => (x, count x)))
    {x : ℤ} (hx : x ∈ profileDeviations) : deviationCount A x = count x := by
  have hmem : (x, deviationCount A x) ∈ profileDeviations.map (fun x => (x, count x)) := by
    rw [← hp]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, _, hxy, hc⟩ := by
    simpa only [List.mem_map, Prod.mk.injEq] using hmem
  simpa only [hxy] using hc.symm

private theorem red_class_sum (h : Avoiding A) (i : V) (x : ℤ) :
    (redDeviationCount A i x : ℤ) = ∑ j, if dev A j = x then A i j else 0 := by
  calc
    _ = ∑ j ∈ (neighbors A i).filter (fun j => dev A j = x), (1 : ℤ) := by
      simp [redDeviationCount]
    _ = _ := by
      rw [neighbors, Finset.filter_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : dev A j = x
      · rcases h.binary i j with ha | ha <;> simp [hj, ha]
      · simp [hj]

private theorem triangle_weight (h : Avoiding A)
    (hclasses : ∀ i, dev A i = -2 ∨ dev A i = -1 ∨ dev A i = 0 ∨ dev A i = 1) (i : V) :
    (∑ j, A i j * dev A j) = -2 * (redDeviationCount A i (-2) : ℤ) -
      (redDeviationCount A i (-1) : ℤ) + (redDeviationCount A i 1 : ℤ) := by
  simp only [red_class_sum h, Finset.mul_sum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases hclasses j with hj | hj | hj | hj <;> norm_num [hj]
  ring

private theorem mixed_red_row_bound (h : Avoiding A) {i j : V}
    (hi : dev A i = -2) (hj : dev A j = 1) (hr : A i j = 1) :
    9 ≤ rowDeficit A i + rowDeficit A j := by
  have hpair := pair_deficit_bound h (red_ne h hr)
  have habs := neg_le_abs ((dev A i - dev A j) *
    (1 - (3 + dev A i + dev A j) * signMatrix A i j + 2 * deficit A i j))
  norm_num [hi, hj, signMatrix_offdiag A (red_ne h hr), hr] at hpair habs
  have hn := deficit_nonnegative h i j
  omega

private theorem triangleProfile_excluded (h : Avoiding A) {q : ℕ} (hq : q ≤ 1) :
    profileOf A ≠ triangleProfile q := by
  intro hp
  have hcount {x : ℤ} (hx : x ∈ profileDeviations) :
      deviationCount A x = triangleMultiplicity q x := count_of_multiplicity hp hx
  have hnegCount : deviationCount A (-2) = 2 := by
    simpa [triangleMultiplicity] using hcount (x := -2) (by decide)
  have honeCount : deviationCount A 1 = 4 - q := by
    simpa [triangleMultiplicity] using hcount (x := 1) (by decide)
  have hminusOneCount : deviationCount A (-1) = q := by
    simpa [triangleMultiplicity] using hcount (x := -1) (by decide)
  have hclasses (i : V) : dev A i = -2 ∨ dev A i = -1 ∨ dev A i = 0 ∨ dev A i = 1 := by
    have hmem : dev A i ∈ profileDeviations := by
      obtain ⟨hl, hh⟩ := dev_range h i
      simp [profileDeviations, nonzeroDeviations]
      omega
    have hpos : 0 < deviationCount A (dev A i) := Finset.card_pos.mpr ⟨i, by simp⟩
    by_contra! hnone
    rw [hcount hmem] at hpos
    simp [triangleMultiplicity, hnone.1, hnone.2.1, hnone.2.2.1, hnone.2.2.2] at hpos
  have hsum : devSum A = -2 * (q : ℤ) := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    interval_cases q <;> decide
  have hpageCap : profileTotal (profileOf A) (fun x => if x = -4 then 1 else 0) = 0 := by
    rw [hp]
    interval_cases q <;> decide
  let a (i : V) := redDeviationCount A i (-2)
  let b (i : V) := redDeviationCount A i (-1)
  let c (i : V) := redDeviationCount A i 1
  have hrowOne {i : V} (hi : dev A i = 1) :
      rowDeficit A i = -1 - 2 * q + 4 * (a i : ℤ) + 2 * (b i : ℤ) - 2 * (c i : ℤ) := by
    rw [dev_row_identity, hsum, hi, triangle_weight h hclasses i]
    dsimp [a, b, c]
    ring
  have ha (i : V) : a i ≤ 2 := by
    have ha := red_deviation_count_available h i (-2)
    rw [hnegCount] at ha
    dsimp [a]
    omega
  have hb (i : V) : b i ≤ q := by
    have hb := red_deviation_count_available h i (-1)
    rw [hminusOneCount] at hb
    dsimp [b]
    omega
  have hrowNeg {i : V} (hi : dev A i = -2) : rowDeficit A i ≤ 6 - 2 * (c i : ℤ) := by
    have hcap := red_deviation_count_available h i (-2)
    simp [hi, hnegCount] at hcap
    have hbi := hb i
    have hr := dev_row_identity A i
    rw [hsum, hi, triangle_weight h hclasses i] at hr
    norm_num at hr
    dsimp [b] at hbi
    dsimp [c]
    omega
  let vertices (x : ℤ) := (Finset.univ : Finset V).filter (fun j => dev A j = x)
  let redClass (i : V) (x : ℤ) := (neighbors A i).filter (fun j => dev A j = x)
  have hsub (i : V) (x : ℤ) : redClass i x ⊆ vertices x := by
    intro j hj
    simp only [redClass, Finset.mem_filter] at hj
    simpa [vertices] using hj.2
  have hmem (i j : V) (x : ℤ) : j ∈ redClass i x ↔ A i j = 1 ∧ dev A j = x := by
    simp [redClass, neighbors]
  have hfull {i j : V} (hcnt : a i = 2) (hj : dev A j = -2) : A i j = 1 := by
    have hcard : (vertices (-2)).card ≤ (redClass i (-2)).card := by
      change deviationCount A (-2) ≤ a i
      rw [hnegCount, hcnt]
    have heq := Finset.eq_of_subset_of_card_le (hsub i (-2)) hcard
    have hj' : j ∈ vertices (-2) := by simp [vertices, hj]
    rw [← heq] at hj'
    exact ((hmem i j (-2)).mp hj').1
  have hposRed {i j : V} (hj : dev A j = 1) (hij : A i j = 1) : 1 ≤ c i :=
    Finset.card_pos.mpr ⟨j, (hmem i j 1).mpr ⟨hij, hj⟩⟩
  obtain ⟨m, hm⟩ : ∃ m : V, dev A m = -2 := by
    have hc : 0 < (vertices (-2)).card := by change 0 < deviationCount A (-2); omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hc
    exact ⟨m, by simpa [vertices] using hm⟩
  -- A red positive pair forces both endpoints to meet both deviation-minus-two vertices.
  have hnoRedOne {i j : V} (hi : dev A i = 1) (hj : dev A j = 1) (hr : A i j = 1) :
      False := by
    have hpage := red_high_sum_page_population h hr (by omega)
    norm_num [hi, hj, hpageCap] at hpage
    obtain ⟨hdi, hdj⟩ := pair_deficit_le_row h i j
    have hci := hposRed hj hr
    have hcj := hposRed hi ((h.symm j i).trans hr)
    have hri := hrowOne hi
    have hrj := hrowOne hj
    have hai := ha i
    have haj := ha j
    have hbi := hb i
    have hbj := hb j
    have hmi : A m i = 1 := (h.symm m i).trans (hfull (by omega) hm)
    have hmj : A m j = 1 := (h.symm m j).trans (hfull (by omega) hm)
    have htwo : 2 ≤ c m := by
      have hsub : ({i, j} : Finset V) ⊆ redClass m 1 :=
        Finset.insert_subset_iff.mpr ⟨(hmem m i 1).mpr ⟨hmi, hi⟩,
          Finset.singleton_subset_iff.mpr ((hmem m j 1).mpr ⟨hmj, hj⟩)⟩
      change 2 ≤ (redClass m 1).card
      simpa [Finset.card_pair (red_ne h hr)] using Finset.card_le_card hsub
    have hrm := hrowNeg hm
    have hmix := mixed_red_row_bound h hm hi hmi
    omega
  -- With no red positive pair, a positive vertex must still meet both negative vertices.
  have honeFull {i : V} (hi : dev A i = 1) : a i = 2 := by
    have hcz : c i = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hr, hj⟩ := (hmem i j 1).mp hj
      exact hnoRedOne hi hj hr
    have hri := hrowOne hi
    have hnonneg := row_deficit_nonnegative h i
    have hbi := hb i
    have hai := ha i
    have hpos : 0 < a i := by omega
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    obtain ⟨hr, hj⟩ := (hmem i j (-2)).mp hj
    have hr' := (h.symm j i).trans hr
    have hcj := hposRed hi hr'
    have hrj := hrowNeg hj
    have hmix := mixed_red_row_bound h hj hi hr'
    omega
  have hmeetAll : vertices 1 ⊆ redClass m 1 := by
    intro i hi
    have hd : dev A i = 1 := (Finset.mem_filter.mp hi).2
    exact (hmem m i 1).mpr ⟨(h.symm m i).trans (hfull (honeFull hd) hm), hd⟩
  have hlarge := Finset.card_le_card hmeetAll
  change deviationCount A 1 ≤ c m at hlarge
  rw [honeCount] at hlarge
  obtain ⟨i, hi⟩ : ∃ i : V, dev A i = 1 := by
    have hc : 0 < (vertices 1).card := by change 0 < deviationCount A 1; omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
    exact ⟨i, by simpa [vertices] using hi⟩
  have hr := (h.symm m i).trans (hfull (honeFull hi) hm)
  have hmix := mixed_red_row_bound h hm hi hr
  have hrm := hrowNeg hm
  have hri := hrowOne hi
  have hai := ha i
  have hbi := hb i
  omega

theorem twoNegTwoOneNegOneThreePositiveProfile_excluded (h : Avoiding A) :
    profileOf A ≠ twoNegTwoOneNegOneThreePositiveProfile := by
  change profileOf A ≠ triangleProfile 1
  exact triangleProfile_excluded h (by decide)

theorem twoNegTwoFourPositiveProfile_excluded (h : Avoiding A) :
    profileOf A ≠ twoNegTwoFourPositiveProfile := by
  change profileOf A ≠ triangleProfile 0
  exact triangleProfile_excluded h (by decide)

def twoNegOneFourPositiveProfile : Profile :=
  [(-4, 0), (-3, 0), (-2, 0), (-1, 2), (1, 4), (2, 0), (3, 0), (4, 0), (5, 0), (0, 29)]

private theorem red_negative_positive_row_bound (h : Avoiding A) {i j : V}
    (hi : dev A i = -1) (hj : dev A j = 1) (hr : A i j = 1) :
    8 ≤ rowDeficit A i + rowDeficit A j := by
  have hpair := pair_deficit_bound h (red_ne h hr)
  have habs := neg_le_abs ((dev A i - dev A j) *
    (1 - (3 + dev A i + dev A j) * signMatrix A i j + 2 * deficit A i j))
  norm_num [hi, hj, signMatrix_offdiag A (red_ne h hr), hr] at hpair habs
  have hn := deficit_nonnegative h i j
  omega

private theorem red_zero_positive_row_bound (h : Avoiding A) {i j : V}
    (hi : dev A i = 0) (hj : dev A j = 1) (hr : A i j = 1) :
    5 + 4 * deficit A i j ≤ rowDeficit A i + rowDeficit A j := by
  have hpair := pair_deficit_bound h (red_ne h hr)
  have habs := neg_le_abs ((dev A i - dev A j) *
    (1 - (3 + dev A i + dev A j) * signMatrix A i j + 2 * deficit A i j))
  norm_num [hi, hj, signMatrix_offdiag A (red_ne h hr), hr] at hpair habs
  omega

theorem twoNegOneFourPositiveProfile_excluded (h : Avoiding A) :
    profileOf A ≠ twoNegOneFourPositiveProfile := by
  intro hp
  let count (x : ℤ) := if x = -1 then 2 else if x = 0 then 29 else if x = 1 then 4 else 0
  have hcount {x : ℤ} (hx : x ∈ profileDeviations) : deviationCount A x = count x := by
    apply count_of_multiplicity (count := count) _ hx
    exact hp
  have hnegTwo : deviationCount A (-2) = 0 := by
    simpa [count] using hcount (x := -2) (by decide)
  have hneg : deviationCount A (-1) = 2 := by
    simpa [count] using hcount (x := -1) (by decide)
  have hpos : deviationCount A 1 = 4 := by
    simpa [count] using hcount (x := 1) (by decide)
  have hclasses (i : V) : dev A i = -1 ∨ dev A i = 0 ∨ dev A i = 1 := by
    have hmem : dev A i ∈ profileDeviations := by
      obtain ⟨hl, hh⟩ := dev_range h i
      simp [profileDeviations, nonzeroDeviations]
      omega
    have hpos : 0 < deviationCount A (dev A i) := Finset.card_pos.mpr ⟨i, by simp⟩
    by_contra! hnone
    rw [hcount hmem] at hpos
    simp [count, hnone.1, hnone.2.1, hnone.2.2] at hpos
  have hsum : devSum A = 2 := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    decide
  have hpage : profileTotal (profileOf A) (fun x => if x = -4 then 1 else 0) = 0 := by
    rw [hp]
    decide
  let b (i : V) := redDeviationCount A i (-1)
  let c (i : V) := redDeviationCount A i 1
  have hrow (i : V) :
      rowDeficit A i = 4 - 2 * dev A i - (dev A i)^2 + 2 * (b i : ℤ) - 2 * (c i : ℤ) := by
    have ha := red_deviation_count_available h i (-2)
    rw [hnegTwo] at ha
    have haz : redDeviationCount A i (-2) = 0 := by omega
    rw [dev_row_identity, hsum, triangle_weight h (fun j => Or.inr (hclasses j)) i, haz]
    dsimp [b, c]
    ring
  have hb (i : V) : b i + (if dev A i = -1 then 1 else 0) ≤ 2 :=
    hneg ▸ red_deviation_count_available h i (-1)
  have hmem (i j : V) (x : ℤ) :
      j ∈ (neighbors A i).filter (fun k => dev A k = x) ↔ A i j = 1 ∧ dev A j = x := by
    simp [neighbors]
  have hcRed {i j : V} (hj : dev A j = 1) (hr : A i j = 1) : 1 ≤ c i :=
    Finset.card_pos.mpr ⟨j, (hmem i j 1).mpr ⟨hr, hj⟩⟩
  have hnoRed {i j : V} (hi : dev A i = 1) (hj : dev A j = 1) (hr : A i j = 1) :
      False := by
    have hcap := red_high_sum_page_population h hr (by omega)
    norm_num [hi, hj, hpage] at hcap
    have hdi := (pair_deficit_le_row h i j).1
    have hri := hrow i
    have hbi := hb i
    have hci := hcRed hj hr
    norm_num [hi] at hri hbi
    omega
  have hpositiveRow {i : V} (hi : dev A i = 1) : rowDeficit A i = 1 + 2 * (b i : ℤ) := by
    have hcz : c i = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hr, hj⟩ := (hmem i j 1).mp hj
      exact hnoRed hi hj hr
    norm_num [hrow, hi, hcz]
  -- The odd red pair of a positive vertex cannot meet a zero if its row deficit is one.
  have hpositiveNeedsNegative {i : V} (hi : dev A i = 1) : 1 ≤ b i := by
    by_contra! hbi
    have hri := hpositiveRow hi
    obtain ⟨j, hj, ht⟩ := odd_deviation_has_odd_red_pair h i (by norm_num [hi])
    have hr : A i j = 1 := by simpa [neighbors] using hj
    rcases hclasses j with hj | hj | hj
    · have hpos : 0 < b i := Finset.card_pos.mpr ⟨j, (hmem i j (-1)).mpr ⟨hr, hj⟩⟩
      omega
    · have hr' := (h.symm j i).trans hr
      have hcap := red_zero_positive_row_bound h hj hi hr'
      have hrj := hrow j
      have hbj := hb j
      have hcj := hcRed hi hr'
      have ht' := deficit_nonnegative h j i
      rw [deficit_symm h.symm i j] at ht
      norm_num [hj] at hrj hbj
      omega
    · exact hnoRed hi hj hr
  have hnegativeCap (u : ℤ) (hu : 1 ≤ u)
      (hupper : ∀ i, dev A i = 1 → rowDeficit A i ≤ u)
      {j : V} (hj : dev A j = -1) : 2 * (c j : ℤ) ≤ u - 1 := by
    by_cases hc : 0 < c j
    · obtain ⟨i, hi⟩ := Finset.card_pos.mp hc
      obtain ⟨hr, hi⟩ := (hmem j i 1).mp hi
      have hpair := red_negative_positive_row_bound h hj hi hr
      have hri := hupper i hi
      have hrj := hrow j
      have hbj := hb j
      norm_num [hj] at hrj hbj
      omega
    · omega
  let positive := (Finset.univ : Finset V).filter (fun i => dev A i = 1)
  let negative := (Finset.univ : Finset V).filter (fun i => dev A i = -1)
  have hcardPos : positive.card = 4 := hpos
  have hcardNeg : negative.card = 2 := hneg
  have hbalance : (∑ i ∈ positive, (b i : ℤ)) = ∑ j ∈ negative, (c j : ℤ) := by
    dsimp [b, c]
    simp only [red_class_sum h, ← Finset.sum_filter]
    change (∑ i ∈ positive, ∑ j ∈ negative, A i j) = ∑ j ∈ negative, ∑ i ∈ positive, A j i
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => h.symm i j))
  have hincidenceCap (u : ℤ) (hu : 1 ≤ u)
      (hupper : ∀ i, dev A i = 1 → rowDeficit A i ≤ u) (k : ℤ) (hk : u - 1 ≤ 2 * k) :
      (∑ i ∈ positive, (b i : ℤ)) ≤ 2 * k := by
    rw [hbalance]
    calc
      _ ≤ ∑ j ∈ negative, k := by
        apply Finset.sum_le_sum
        intro j hj
        have hc := hnegativeCap u hu hupper (Finset.mem_filter.mp hj).2
        omega
      _ = 2 * k := by simp [hcardNeg, mul_comm]
  have hupperFive (i : V) (hi : dev A i = 1) : rowDeficit A i ≤ 5 := by
    have hbi := hb i
    norm_num [hi] at hbi
    rw [hpositiveRow hi]
    omega
  have hsumFour := hincidenceCap 5 (by decide) hupperFive 2 (by decide)
  have hsumOne : (∑ i ∈ positive, (1 : ℤ)) = 4 := by simp [hcardPos]
  have hsingle (i : V) (hi : dev A i = 1) : b i = 1 := by
    have hmem : i ∈ positive := by simp [positive, hi]
    have hle : (b i : ℤ) - 1 ≤ ∑ j ∈ positive, ((b j : ℤ) - 1) :=
      Finset.single_le_sum (s := positive) (f := fun j => (b j : ℤ) - 1) (fun j hj => by
        have hbj := hpositiveNeedsNegative (Finset.mem_filter.mp hj).2
        exact sub_nonneg.mpr (by exact_mod_cast hbj)) hmem
    rw [Finset.sum_sub_distrib, hsumOne] at hle
    have hlo := hpositiveNeedsNegative hi
    omega
  have hupperThree (i : V) (hi : dev A i = 1) : rowDeficit A i ≤ 3 := by
    norm_num [hpositiveRow hi, hsingle i hi]
  have hsumTwo := hincidenceCap 3 (by decide) hupperThree 1 (by decide)
  have hsumLower : (∑ i ∈ positive, (1 : ℤ)) ≤ ∑ i ∈ positive, (b i : ℤ) := by
    apply Finset.sum_le_sum
    intro i hi
    exact_mod_cast hpositiveNeedsNegative (Finset.mem_filter.mp hi).2
  omega

#print axioms twoNegTwoOneNegOneThreePositiveProfile_excluded
#print axioms twoNegTwoFourPositiveProfile_excluded
#print axioms twoNegOneFourPositiveProfile_excluded

end LeapsInBounds.Proofs.BookRamsey611
