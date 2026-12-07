module

public import LeapsInBounds.Proofs.BookRamsey611.RedPageRestriction
public import LeapsInBounds.Proofs.BookRamsey611.StatePruning

@[expose] public section

/-! # Profile exclusions using the red-page deviation bound -/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def redPageTailProfile (count : ℤ → ℕ) : Profile :=
  profileDeviations.map fun x => (x, count x)

private theorem count_of_profile {count : ℤ → ℕ}
    (hp : profileOf A = redPageTailProfile count) {x : ℤ} (hx : x ∈ profileDeviations) :
    deviationCount A x = count x := by
  have hmem : (x, deviationCount A x) ∈ redPageTailProfile count := by
    rw [← hp]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, _, hxy, hc⟩ := by
    simpa only [redPageTailProfile, List.mem_map, Prod.mk.injEq] using hmem
  simpa only [hxy] using hc.symm

private theorem positive_count_of_profile (h : Avoiding A) {count : ℤ → ℕ}
    (hp : profileOf A = redPageTailProfile count) (i : V) : 0 < count (dev A i) := by
  have hmem : dev A i ∈ profileDeviations := by
    obtain ⟨hl, hh⟩ := dev_range h i
    simp [profileDeviations, nonzeroDeviations]
    omega
  rw [← count_of_profile hp hmem]
  exact Finset.card_pos.mpr ⟨i, by simp⟩

private theorem red_positive_pair_deficit (h : Avoiding A)
    (hmin : ∀ i, -3 ≤ dev A i) {i j : V} (hi : dev A i = 1) (hj : dev A j = 1)
    (hr : A i j = 1) : deficit A i j = 5 := by
  have hempty : redPages A i j = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro k hk
    obtain ⟨hik, hjk⟩ := mem_redPages.mp hk
    have hb := red_page_deviation_bound h hr (by omega) hik hjk
    have hlow := hmin k
    omega
  have hc := red_pages_card h hr
  simp [hempty] at hc
  omega

private theorem red_positive_deficit_lower (h : Avoiding A)
    (hmin : ∀ i, -3 ≤ dev A i) {i : V} (hi : dev A i = 1) :
    5 * (redDeviationCount A i 1 : ℤ) ≤ rowDeficit A i := by
  let positive := (neighbors A i).filter (fun j => dev A j = 1)
  have hsum : (∑ j ∈ positive, deficit A i j) = ∑ _j ∈ positive, (5 : ℤ) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hmem := Finset.mem_filter.mp hj
    exact red_positive_pair_deficit h hmin hi hmem.2 (by simpa [neighbors] using hmem.1)
  have hle : (∑ j ∈ positive, deficit A i j) ≤ rowDeficit A i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ =>
      deficit_nonnegative h i j)
  rw [hsum] at hle
  simpa [positive, redDeviationCount, mul_comm] using hle

def tenPositiveRedPageProfile : Profile :=
  redPageTailProfile fun x => if x = 0 then 25 else if x = 1 then 10 else 0

theorem tenPositiveRedPageProfile_excluded (h : Avoiding A) :
    profileOf A ≠ tenPositiveRedPageProfile := by
  intro hp
  have hclasses (i : V) : dev A i = 0 ∨ dev A i = 1 := by
    have hc := positive_count_of_profile h
      (count := fun x => if x = 0 then 25 else if x = 1 then 10 else 0) hp i
    by_contra! hne
    simp [hne.1, hne.2] at hc
  have hmin (i : V) : -3 ≤ dev A i := by
    rcases hclasses i with hi | hi <;> omega
  have hX : devSum A = 10 := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    decide
  have hweight (i : V) : (∑ j, A i j * dev A j) = (redDeviationCount A i 1 : ℤ) := by
    calc
      _ = ∑ j ∈ (neighbors A i).filter (fun j => dev A j = 1), (1 : ℤ) := by
        rw [neighbors, Finset.filter_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        rcases hclasses j with hj | hj
        · simp [hj]
        · rcases h.binary i j with ha | ha <;> simp [hj, ha]
      _ = _ := by simp [redDeviationCount]
  let least (x : ℤ) := if x = 1 then (7 : ℤ) else 0
  have hlow (i : V) : least (dev A i) ≤ rowDeficit A i := by
    rcases hclasses i with hi | hi
    · simpa [least, hi] using row_deficit_nonnegative h i
    · have hrow := dev_row_identity A i
      norm_num [hX, hweight, hi] at hrow
      have hred := red_positive_deficit_lower h hmin hi
      simp only [least, hi, ite_true]
      omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlow i)
  have hbudget := global_deficit_sum h.symm
  rw [← profileDeficitBudget_eq h, hp] at hbudget
  rw [← sum_profileOf h least, hp, hbudget] at hsum
  exact (by decide : ¬ (70 : ℤ) ≤ 50) hsum

def sixPositiveRedPageProfile : Profile :=
  redPageTailProfile fun x => if x = -2 then 3 else if x = 0 then 26 else if x = 1 then 6 else 0

def fivePositiveRedPageProfile : Profile :=
  redPageTailProfile fun x =>
    if x = -3 then 1 else if x = -2 then 1 else if x = 0 then 28 else if x = 1 then 5 else 0

private theorem red_class_count_eq_sum (h : Avoiding A) (i : V) (x : ℤ) :
    (redDeviationCount A i x : ℤ) =
      ∑ j ∈ (Finset.univ : Finset V).filter (fun j => dev A j = x), A i j := by
  calc
    _ = ∑ j ∈ (neighbors A i).filter (fun j => dev A j = x), (1 : ℤ) := by
      simp [redDeviationCount]
    _ = _ := by
      rw [neighbors, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : dev A j = x
      · rcases h.binary i j with ha | ha <;> simp [hj, ha]
      · simp [hj]

private theorem weighted_dev_tail (h : Avoiding A)
    (hclasses : ∀ i, dev A i = -3 ∨ dev A i = -2 ∨ dev A i = 0 ∨ dev A i = 1) (i : V) :
    (∑ j, A i j * dev A j) = -3 * (redDeviationCount A i (-3) : ℤ) +
      (-2) * (redDeviationCount A i (-2) : ℤ) + (redDeviationCount A i 1 : ℤ) := by
  simp only [red_class_count_eq_sum h, Finset.sum_filter, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases hclasses j with hj | hj | hj | hj <;> norm_num [hj] <;> ring

private theorem zero_sum_positive_row (h : Avoiding A)
    (hclasses : ∀ i, dev A i = -3 ∨ dev A i = -2 ∨ dev A i = 0 ∨ dev A i = 1)
    (hX : devSum A = 0) {i : V} (hi : dev A i = 1) :
    rowDeficit A i = -1 + 6 * (redDeviationCount A i (-3) : ℤ) +
      4 * (redDeviationCount A i (-2) : ℤ) - 2 * (redDeviationCount A i 1 : ℤ) := by
  rw [dev_row_identity, hX, hi, weighted_dev_tail h hclasses i]
  ring

private theorem zero_sum_positive_row_lower (h : Avoiding A)
    (hclasses : ∀ i, dev A i = -3 ∨ dev A i = -2 ∨ dev A i = 0 ∨ dev A i = 1)
    (hX : devSum A = 0) {i : V} (hi : dev A i = 1) : 3 ≤ rowDeficit A i := by
  have hmin (j : V) : -3 ≤ dev A j := by
    rcases hclasses j with hj | hj | hj | hj <;> omega
  have hrow := zero_sum_positive_row h hclasses hX hi
  have hred := red_positive_deficit_lower h hmin hi
  have hnonneg := row_deficit_nonnegative h i
  omega

theorem sixPositiveRedPageProfile_excluded (h : Avoiding A) :
    profileOf A ≠ sixPositiveRedPageProfile := by
  intro hp
  have hclasses (i : V) : dev A i = -3 ∨ dev A i = -2 ∨ dev A i = 0 ∨ dev A i = 1 := by
    have hc := positive_count_of_profile h
      (count := fun x => if x = -2 then 3 else if x = 0 then 26 else if x = 1 then 6 else 0) hp i
    by_contra! hne
    simp [hne.2.1, hne.2.2.1, hne.2.2.2] at hc
  have hX : devSum A = 0 := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    decide
  let least (x : ℤ) := if x = 1 then (3 : ℤ) else 0
  have hlow (i : V) : least (dev A i) ≤ rowDeficit A i := by
    by_cases hi : dev A i = 1
    · simpa [least, hi] using zero_sum_positive_row_lower h hclasses hX hi
    · simpa [least, hi] using row_deficit_nonnegative h i
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlow i)
  have hbudget := global_deficit_sum h.symm
  rw [← profileDeficitBudget_eq h, hp] at hbudget
  rw [← sum_profileOf h least, hp, hbudget] at hsum
  exact (by decide : ¬ (18 : ℤ) ≤ 16) hsum

theorem fivePositiveRedPageProfile_excluded (h : Avoiding A) :
    profileOf A ≠ fivePositiveRedPageProfile := by
  intro hp
  let count (x : ℤ) :=
    if x = -3 then 1 else if x = -2 then 1 else if x = 0 then 28 else if x = 1 then 5 else 0
  have hcount {x : ℤ} (hx : x ∈ profileDeviations) : deviationCount A x = count x :=
    count_of_profile hp hx
  have hclasses (i : V) : dev A i = -3 ∨ dev A i = -2 ∨ dev A i = 0 ∨ dev A i = 1 := by
    have hc := positive_count_of_profile h (count := count) hp i
    by_contra! hne
    simp [count, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2] at hc
  have hmin (i : V) : -3 ≤ dev A i := by
    rcases hclasses i with hi | hi | hi | hi <;> omega
  have hX : devSum A = 0 := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    decide
  let least (x : ℤ) := if x = 1 then (3 : ℤ) else x % 2
  have hlow (i : V) : least (dev A i) ≤ rowDeficit A i := by
    by_cases hi : dev A i = 1
    · simpa [least, hi] using zero_sum_positive_row_lower h hclasses hX hi
    · simpa [least, hi] using vertex_parity_le_row_deficit h i
  have hred_neighbor (i : V) (hi : dev A i = 1) : redDeviationCount A i (-2) = 1 := by
    have hb := row_state_budget h least hlow i
    rw [hp, hi] at hb
    change rowDeficit A i - 3 + 16 ≤ 16 at hb
    have hlo := zero_sum_positive_row_lower h hclasses hX hi
    have hred := red_positive_deficit_lower h hmin hi
    have hr := zero_sum_positive_row h hclasses hX hi
    omega
  let negativeTwo := (Finset.univ : Finset V).filter (fun i => dev A i = -2)
  have hnegTwo : deviationCount A (-2) = 1 := hcount (by decide)
  obtain ⟨i, hiSet⟩ := Finset.card_eq_one.mp (show negativeTwo.card = 1 from hnegTwo)
  have hi : dev A i = -2 := (Finset.mem_filter.mp (show i ∈ negativeTwo by simp [hiSet])).2
  have hred_to (j : V) (hj : dev A j = 1) : A i j = 1 := by
    have hpos : 0 < redDeviationCount A j (-2) := by rw [hred_neighbor j hj]; decide
    obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
    have hkmem := Finset.mem_filter.mp hk
    have hkset : k ∈ negativeTwo := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkmem.2⟩
    have hki : k = i := by simpa [hiSet] using hkset
    have hjk : A j k = 1 := by simpa [neighbors] using hkmem.1
    exact (h.symm i j).trans (hki ▸ hjk)
  have hpos_count : (redDeviationCount A i 1 : ℤ) = 5 := by
    rw [red_class_count_eq_sum h]
    have hsum : (∑ j ∈ (Finset.univ : Finset V).filter (fun j => dev A j = 1), A i j) =
        ∑ _j ∈ (Finset.univ : Finset V).filter (fun j => dev A j = 1), (1 : ℤ) := by
      exact Finset.sum_congr rfl (fun j hj => hred_to j (Finset.mem_filter.mp hj).2)
    have hc : deviationCount A 1 = 5 := hcount (by decide)
    rw [hsum]
    simpa [deviationCount] using congrArg (fun n : ℕ => (n : ℤ)) hc
  have hnegThree : deviationCount A (-3) = 1 := hcount (by decide)
  have ha := red_deviation_count_available h i (-2)
  have hb := red_deviation_count_available h i (-3)
  norm_num [hi, hnegTwo, hnegThree] at ha hb
  have hr := dev_row_identity A i
  norm_num [hX, hi, weighted_dev_tail h hclasses i, hpos_count] at hr
  have hn := row_deficit_nonnegative h i
  omega

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.tenPositiveRedPageProfile_excluded
#print axioms LeapsInBounds.Proofs.BookRamsey611.sixPositiveRedPageProfile_excluded
#print axioms LeapsInBounds.Proofs.BookRamsey611.fivePositiveRedPageProfile_excluded
