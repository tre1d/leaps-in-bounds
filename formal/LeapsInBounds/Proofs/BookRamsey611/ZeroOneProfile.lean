module

public import LeapsInBounds.Proofs.BookRamsey611.StateTracePilot

@[expose] public section

/-!
# The profile with four deviations equal to one

A mixed red pair has zero deficit. Each deviation-one vertex must therefore
have a deviation-one red neighbor to supply its odd red row deficit. The
pair and row bounds then cap every vertex at one such red neighbor, whereas
the four deviation-one vertices contribute 68 red incidences.
-/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def zeroOneProfile : Profile :=
  profileDeviations.map fun x => (x, if x = 0 then 31 else if x = 1 then 4 else 0)

private theorem red_one_count_as_sum (h : Avoiding A) (i : V) :
    (redDeviationCount A i 1 : ℤ) =
      ∑ j ∈ (Finset.univ : Finset V).filter (fun j => dev A j = 1), A i j := by
  calc
    (redDeviationCount A i 1 : ℤ) =
        ∑ j ∈ (neighbors A i).filter (fun j => dev A j = 1), (1 : ℤ) := by
      simp [redDeviationCount]
    _ = _ := by
      rw [neighbors, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hj : dev A j = 1
      · rcases h.binary i j with ha | ha <;> simp [hj, ha]
      · simp [hj]

private theorem mixed_red_pair_bound (h : Avoiding A) {i j : V}
    (hi : dev A i = 0) (hj : dev A j = 1) (hr : A i j = 1) :
    5 + 4 * deficit A i j ≤ rowDeficit A i + rowDeficit A j := by
  have hb := pair_deficit_bound h (red_ne h hr)
  have hs := neg_le_abs ((dev A i - dev A j) *
    (1 - (3 + dev A i + dev A j) * signMatrix A i j + 2 * deficit A i j))
  norm_num [hi, hj, signMatrix_offdiag A (red_ne h hr), hr] at hb hs
  omega

theorem zeroOneProfile_excluded (h : Avoiding A) : profileOf A ≠ zeroOneProfile := by
  intro hp
  have hcount (x : ℤ) (hx : x ∈ profileDeviations) :
      deviationCount A x = if x = 0 then 31 else if x = 1 then 4 else 0 := by
    have hmem : (x, deviationCount A x) ∈ zeroOneProfile := by
      rw [← hp]
      exact List.mem_map.mpr ⟨x, hx, rfl⟩
    simp only [zeroOneProfile, List.mem_map, Prod.mk.injEq] at hmem
    obtain ⟨y, _, hyx, hy⟩ := hmem
    simpa only [hyx] using hy.symm
  have hclasses (i : V) : dev A i = 0 ∨ dev A i = 1 := by
    have hmem : dev A i ∈ profileDeviations := by
      obtain ⟨hl, hh⟩ := dev_range h i
      simp [profileDeviations, nonzeroDeviations]
      omega
    have hpos : 0 < deviationCount A (dev A i) := Finset.card_pos.mpr ⟨i, by simp⟩
    by_contra! hnot
    have hzero := hcount _ hmem
    simp [hnot.1, hnot.2] at hzero
    omega
  have hxsum : devSum A = 4 := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    decide
  let c (i : V) : ℤ := redDeviationCount A i 1
  have hc_nonneg (i : V) : 0 ≤ c i := Int.natCast_nonneg _
  have hc_pos (i : V) : 0 < c i ↔ ∃ j, A i j = 1 ∧ dev A j = 1 := by
    change 0 < (redDeviationCount A i 1 : ℤ) ↔ _
    constructor
    · intro hi
      have hpos : 0 < redDeviationCount A i 1 := by exact_mod_cast hi
      obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
      exact ⟨j, by simpa [neighbors] using hj⟩
    · rintro ⟨j, hr, hd⟩
      have hpos : 0 < redDeviationCount A i 1 :=
        Finset.card_pos.mpr ⟨j, by simp [neighbors, hr, hd]⟩
      exact_mod_cast hpos
  have hweighted (i : V) : (∑ j, A i j * dev A j) = c i := by
    rw [show c i = ∑ j ∈ (Finset.univ : Finset V).filter (fun j => dev A j = 1), A i j
      from red_one_count_as_sum h i, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases hclasses j with hj | hj <;> norm_num [hj]
  have hrow (i : V) :
      rowDeficit A i = 6 - 2 * dev A i - (dev A i)^2 - 2 * c i := by
    norm_num [dev_row_identity, hxsum, hweighted]
  have hrow_zero (i : V) (hi : dev A i = 0) : rowDeficit A i = 6 - 2 * c i := by
    norm_num [hrow, hi]
  have hrow_one (i : V) (hi : dev A i = 1) : rowDeficit A i = 3 - 2 * c i := by
    norm_num [hrow, hi]
  have hmixed (i j : V) (hi : dev A i = 0) (hj : dev A j = 1) (hr : A i j = 1) :
      deficit A i j = 0 := by
    have hb := mixed_red_pair_bound h hi hj hr
    rw [hrow_zero i hi, hrow_one j hj] at hb
    have hci := (hc_pos i).mpr ⟨j, hr, hj⟩
    have hcj := hc_nonneg j
    have ht := deficit_nonnegative h i j
    omega
  have hone (i : V) (hi : dev A i = 1) : c i = 1 ∧ rowDeficit A i = 1 := by
    obtain ⟨j, hj, hodd⟩ := odd_deviation_has_odd_red_pair h i (by norm_num [hi])
    have hred : A i j = 1 := by simpa [neighbors] using hj
    have hd : dev A j = 1 := by
      rcases hclasses j with hz | ho
      · have hr' : A j i = 1 := (h.symm j i).trans hred
        have ht := (deficit_symm h.symm i j).trans (hmixed j i hz hi hr')
        omega
      · exact ho
    have hci := (hc_pos i).mpr ⟨j, hred, hd⟩
    have hri := hrow_one i hi
    have hnonneg := row_deficit_nonnegative h i
    omega
  have hlocal (i : V) : c i ≤ 1 := by
    rcases hclasses i with hi | hi
    · by_cases hc : 0 < c i
      · obtain ⟨j, hr, hj⟩ := (hc_pos i).mp hc
        have hb := mixed_red_pair_bound h hi hj hr
        rw [hrow_zero i hi, (hone j hj).2, hmixed i j hi hj hr] at hb
        omega
      · omega
    · exact (hone i hi).1.le
  have htotal : (∑ i, c i) = 68 := by
    let high := (Finset.univ : Finset V).filter (fun j => dev A j = 1)
    calc
      (∑ i, c i) = ∑ i, ∑ j ∈ high, A i j :=
        Finset.sum_congr rfl (fun i _ => red_one_count_as_sum h i)
      _ = ∑ j ∈ high, deg A j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_congr rfl (fun i _ => h.symm i j)
      _ = ∑ _j ∈ high, (17 : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hd := (Finset.mem_filter.mp hj).2
        unfold dev at hd
        omega
      _ = 68 := by
        have hc : high.card = 4 := by
          simpa [high, deviationCount] using hcount 1 (by decide)
        norm_num [hc]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  rw [htotal] at hsum
  norm_num at hsum

theorem zeroOneProfile_in_parity : zeroOneProfile ∈ parityProfiles :=
  conditionalCandidate_mem_parity (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem zeroOneProfile_is_new : zeroOneProfile ∉ checkedExclusions := by
  decide +kernel

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.zeroOneProfile_excluded
#print axioms LeapsInBounds.Proofs.BookRamsey611.zeroOneProfile_is_new
