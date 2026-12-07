module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleChargeBalance
public import LeapsInBounds.Proofs.BookRamsey611.TrianglePageCharges
public import LeapsInBounds.Proofs.BookRamsey611.TriangleVertexStates
public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

/-! # Pair and triple checks for integer charge certificates -/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

abbrev CertificateEndpointWeights := ℤ → ℤ → ℤ → Bool → ℤ → ℤ
abbrev CertificateWedgeWeights := ℤ → (ℤ × Bool) → (ℤ × Bool) → ℤ

def certificateEndpointAt (A : V → V → ℤ) (weight : CertificateEndpointWeights) (i j : V) : ℤ :=
  weight (dev A i) (rowDeficit A i) (dev A j) (decide (A i j = 1)) (deficit A i j)

def certificateWedgeAt (A : V → V → ℤ) (weight : CertificateWedgeWeights) (i j k : V) : ℤ :=
  weight (dev A i) (dev A j, decide (A i j = 1)) (dev A k, decide (A i k = 1))

/-- The pair coefficient evaluated from its two endpoint types, color and deficit. -/
def certificatePairScore (endpoint : CertificateEndpointWeights) (page : PageWeights)
    (x y d u : ℤ) (red : Bool) (t : ℤ) : ℤ :=
  pairRedPageCount x y red t * page x y red true +
    pairBluePageCount x y red t * page x y red false -
    endpoint x d y red t - endpoint y u x red t

def certificateTrianglePage (page : PageWeights) (x y : ℤ) (red a b : Bool) : ℤ :=
  if a = b then page x y red a else 0

/-- The triple coefficient evaluated from its deviation types and three cyclic edge colors. -/
def certificateTripleScore (wedge : CertificateWedgeWeights) (page : PageWeights)
    (x y z : ℤ) (ij jk ki : Bool) : ℤ :=
  -(wedge x (y, ij) (z, ki) + certificateTrianglePage page x y ij ki jk +
    (wedge y (z, jk) (x, ij) + certificateTrianglePage page y z jk ij ki) +
    (wedge z (x, ki) (y, jk) + certificateTrianglePage page z x ki jk ij))

variable {A : V → V → ℤ}

theorem certificatePairScore_actual (h : Avoiding A) (endpoint : CertificateEndpointWeights)
    (page : PageWeights) {i j : V} (hne : i ≠ j) :
    pairChargeScore (certificateEndpointAt A endpoint) (pageChargeAt A page) i j =
      certificatePairScore endpoint page (dev A i) (dev A j) (rowDeficit A i)
        (rowDeficit A j) (decide (A i j = 1)) (deficit A i j) := by
  have hsum : sumChargeThirds i j (pageChargeAt A page i j) = ∑ k, pageChargeAt A page i j k := by
    rw [sumChargeThirds, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    obtain ⟨hi, hj⟩ := pageChargeAt_endpoint h page i j
    by_cases hki : k = i
    · subst k
      simp [hi]
    by_cases hjk : j = k
    · subst k
      simp [hj]
    simp [hki, hjk]
  unfold pairChargeScore certificatePairScore certificateEndpointAt
  rw [hsum, pageChargeAt_sum h page hne, ← h.symm i j, ← deficit_symm h.symm i j]

private theorem certificateTrianglePage_actual (h : Avoiding A) (page : PageWeights)
    {i j k : V} (hik : i ≠ k) (hjk : j ≠ k) :
    pageChargeAt A page i j k =
      certificateTrianglePage page (dev A i) (dev A j) (decide (A i j = 1))
        (decide (A i k = 1)) (decide (A j k = 1)) := by
  rcases h.binary i k with hi | hi <;> rcases h.binary j k with hj | hj <;>
    simp [pageChargeAt, certificateTrianglePage, blueAdj, hik, hjk, hi, hj]

theorem certificateTripleScore_actual (h : Avoiding A) (wedge : CertificateWedgeWeights)
    (page : PageWeights) {i j k : V} (hne : distinctTriple i j k) :
    tripleChargeScore (certificateWedgeAt A wedge) (pageChargeAt A page) i j k =
      certificateTripleScore wedge page (dev A i) (dev A j) (dev A k)
        (decide (A i j = 1)) (decide (A j k = 1)) (decide (A k i = 1)) := by
  obtain ⟨hij, hjk, hki⟩ := hne
  unfold tripleChargeScore certificateTripleScore certificateWedgeAt
  rw [certificateTrianglePage_actual h page hki.symm hjk,
    certificateTrianglePage_actual h page hij.symm hki,
    certificateTrianglePage_actual h page hjk.symm hij]
  rw [h.symm i k, h.symm j i, h.symm k j]

def certificatePopulatedDeviations (p : Profile) : List ℤ :=
  profileDeviations.filter fun x => 0 < triangleClassSize p x

theorem actual_deviation_populated (h : Avoiding A) (i : V) :
    dev A i ∈ certificatePopulatedDeviations (profileOf A) := by
  have hrange := dev_range h i
  have hmem : dev A i ∈ profileDeviations := by
    simp [profileDeviations, nonzeroDeviations]
    omega
  apply List.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  simp only [decide_eq_true_eq, triangleClassSize_profileOf h]
  exact Finset.card_pos.mpr ⟨i, by simp⟩

def certificateTypesFit (p : Profile) (types : List ℤ) : Bool :=
  types.all fun x => decide (types.count x ≤ triangleClassSize p x)

private theorem certificateTypesFit_actual (h : Avoiding A) {vertices : List V}
    (hnodup : vertices.Nodup) :
    certificateTypesFit (profileOf A) (vertices.map (dev A)) = true := by
  apply List.all_eq_true.mpr
  intro x _
  simp only [decide_eq_true_eq, triangleClassSize_profileOf h, List.count_eq_length_filter,
    List.filter_map, List.length_map]
  let fiber := vertices.filter (fun v => dev A v == x)
  have hfiber : fiber.Nodup := List.filter_sublist.nodup hnodup
  change fiber.length ≤ deviationCount A x
  rw [← List.toFinset_card_of_nodup hfiber]
  apply Finset.card_le_card
  intro v hv
  have hx := (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
  simpa [deviationCount] using hx

def certificatePairEligible (p : Profile) (x y d u : ℤ) (red : Bool) (t : ℤ) : Bool :=
  certificateTypesFit p [x, y] && pairDeficitFits x y d u red t &&
    highSumPairRule.allows p x y d u red t &&
    decide (0 ≤ t ∧ 0 ≤ pairRedPageCount x y red t ∧ 0 ≤ pairBluePageCount x y red t)

private theorem certificatePairEligible_actual (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    certificatePairEligible (profileOf A) (dev A i) (dev A j) (rowDeficit A i)
      (rowDeficit A j) (decide (A i j = 1)) (deficit A i j) = true := by
  have htypes := certificateTypesFit_actual h (vertices := [i, j]) (by simp [hne])
  change certificateTypesFit (profileOf A) [dev A i, dev A j] = true at htypes
  have hfit := pairDeficitFits_actual h hne (rowDeficit A j) le_rfl
  have hhigh := highSumPairRule.sound h hne (rowDeficit A j) le_rfl
  have hcounts := pair_page_counts h hne
  dsimp only at hcounts
  have hcommonNonneg (C : V → V → ℤ) (hC : ∀ a b, 0 ≤ C a b) : 0 ≤ common C i j :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hC i k) (hC k j)
  have hblueNonneg (a b : V) : 0 ≤ blueAdj A a b := by
    by_cases hab : a = b
    · simp [blueAdj, hab]
    · rcases h.binary a b with ha | ha <;> simp [blueAdj, hab, ha]
  simpa only [certificatePairEligible, Bool.and_eq_true, decide_eq_true_eq] using
    And.intro (And.intro (And.intro htypes hfit) hhigh)
      (And.intro (deficit_nonnegative h i j)
        (And.intro (hcounts.1 ▸ hcommonNonneg A (entry_nonnegative h))
          (hcounts.2 ▸ hcommonNonneg (blueAdj A) hblueNonneg)))

private theorem actual_deficit_in_range (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    (deficit A i j).toNat ∈ List.range 11 := by
  have hfit := pairDeficitFits_actual h hne (rowDeficit A j) le_rfl
  simp only [pairDeficitFits, decide_eq_true_eq] at hfit
  have hcap : deficit A i j ≤ 10 := by
    have hc := hfit.2.2.1
    split at hc
    · omega
    · exact hc.trans (min_le_left _ _)
  exact List.mem_range.mpr (by omega)

/-- Check every allowed pair coefficient from the candidate row-deficit lists. -/
def certificatePairsNonnegative (p : Profile) (rows : ℤ → List ℤ)
    (endpoint : CertificateEndpointWeights) (page : PageWeights) : Bool :=
  let types := certificatePopulatedDeviations p
  types.all fun x => types.all fun y =>
    (rows x).all fun d => (rows y).all fun u => [false, true].all fun red =>
      (List.range 11).all fun n =>
        !certificatePairEligible p x y d u red n ||
          decide (0 ≤ certificatePairScore endpoint page x y d u red n)

theorem certificatePairsNonnegative_sound (h : Avoiding A) {rows : ℤ → List ℤ}
    {endpoint : CertificateEndpointWeights} {page : PageWeights}
    (hrows : ∀ i, rowDeficit A i ∈ rows (dev A i))
    (hcheck : certificatePairsNonnegative (profileOf A) rows endpoint page = true)
    {i j : V} (hne : i ≠ j) :
    0 ≤ pairChargeScore (certificateEndpointAt A endpoint) (pageChargeAt A page) i j := by
  have hi := List.all_eq_true.mp hcheck _ (actual_deviation_populated h i)
  have hj := List.all_eq_true.mp hi _ (actual_deviation_populated h j)
  have hd := List.all_eq_true.mp hj _ (hrows i)
  have hu := List.all_eq_true.mp hd _ (hrows j)
  have hcolor : decide (A i j = 1) ∈ [false, true] := by
    cases decide (A i j = 1) <;> simp
  have hred := List.all_eq_true.mp hu _ hcolor
  have ht := List.all_eq_true.mp hred _ (actual_deficit_in_range h hne)
  rw [Int.toNat_of_nonneg (deficit_nonnegative h i j), certificatePairEligible_actual h hne] at ht
  rw [certificatePairScore_actual h endpoint page hne]
  simpa using ht

def certificateTripleEligible (p : Profile) (x y z : ℤ) (ij jk ki : Bool) : Bool :=
  certificateTypesFit p [x, y, z] &&
    if ij && jk && ki && decide (triangleClassSize p (-4) = 0) then
      decide (x + y + z ≤ 2 ∧ ¬ (x = 1 ∧ y = 1) ∧ ¬ (x = 1 ∧ z = 1) ∧ ¬ (y = 1 ∧ z = 1))
    else true

private theorem certificateTripleEligible_actual (h : Avoiding A) {i j k : V}
    (hne : distinctTriple i j k) :
    certificateTripleEligible (profileOf A) (dev A i) (dev A j) (dev A k)
      (decide (A i j = 1)) (decide (A j k = 1)) (decide (A k i = 1)) = true := by
  obtain ⟨hij, hjk, hki⟩ := hne
  have hnodup : ([i, j, k] : List V).Nodup := by simp [hij, hjk, hki.symm]
  have htypes := certificateTypesFit_actual h hnodup
  change certificateTypesFit (profileOf A) [dev A i, dev A j, dev A k] = true at htypes
  rw [certificateTripleEligible, htypes, Bool.true_and]
  split
  · rename_i hred
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hred
    obtain ⟨⟨⟨hrij, hrjk⟩, hrki⟩, hzero⟩ := hred
    rw [triangleClassSize_profileOf h] at hzero
    have hmin (v : V) : -3 ≤ dev A v := by
      have hv := (dev_range h v).1
      have hne : dev A v ≠ -4 := by
        intro he
        have hpositive : 0 < deviationCount A (-4) := Finset.card_pos.mpr ⟨v, by simp [he]⟩
        omega
      omega
    exact decide_eq_true (red_triangle_certificate_conditions h hmin hrij
      ((h.symm i k).trans hrki) hrjk)
  · rfl

/-- Check every allowed triple coefficient from the deviation types and edge colors. -/
def certificateTriplesNonnegative (p : Profile) (wedge : CertificateWedgeWeights)
    (page : PageWeights) : Bool :=
  let types := certificatePopulatedDeviations p
  let colors := [false, true]
  types.all fun x => types.all fun y => types.all fun z =>
    colors.all fun ij => colors.all fun jk => colors.all fun ki =>
      !certificateTripleEligible p x y z ij jk ki ||
        decide (0 ≤ certificateTripleScore wedge page x y z ij jk ki)

theorem certificateTriplesNonnegative_sound (h : Avoiding A)
    {wedge : CertificateWedgeWeights} {page : PageWeights}
    (hcheck : certificateTriplesNonnegative (profileOf A) wedge page = true)
    {i j k : V} (hne : distinctTriple i j k) :
    0 ≤ tripleChargeScore (certificateWedgeAt A wedge) (pageChargeAt A page) i j k := by
  have hi := List.all_eq_true.mp hcheck _ (actual_deviation_populated h i)
  have hj := List.all_eq_true.mp hi _ (actual_deviation_populated h j)
  have hk := List.all_eq_true.mp hj _ (actual_deviation_populated h k)
  have hcolor (a b : V) : decide (A a b = 1) ∈ [false, true] := by
    cases decide (A a b = 1) <;> simp
  have hij := List.all_eq_true.mp hk _ (hcolor i j)
  have hjk := List.all_eq_true.mp hij _ (hcolor j k)
  have hki := List.all_eq_true.mp hjk _ (hcolor k i)
  rw [certificateTripleEligible_actual h hne] at hki
  rw [certificateTripleScore_actual h wedge page hne]
  simpa using hki

end LeapsInBounds.Proofs.BookRamsey611
