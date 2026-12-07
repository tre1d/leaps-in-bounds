module

public import LeapsInBounds.Proofs.BookRamsey611.PairBudget

@[expose] public section

/-!
# Necessary conditions for pruning a vertex-state table

Each state records a row deficit together with its red-neighbor counts by
degree class. The lemmas here justify the total-deficit and color-range
tests on such a table.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

theorem row_state_budget (h : Avoiding A) (least : ℤ → ℤ)
    (hmin : ∀ i, least (dev A i) ≤ rowDeficit A i) (i : V) :
    rowDeficit A i - least (dev A i) + profileTotal (profileOf A) least ≤
      profileDeficitBudget (profileOf A) := by
  have hr : rowDeficit A i - least (dev A i) ≤
      ∑ j, (rowDeficit A j - least (dev A j)) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (hmin j)) (Finset.mem_univ i)
  rw [profileDeficitBudget_eq h, sum_profileOf h, Finset.sum_sub_distrib,
    global_deficit_sum h.symm] at *
  omega

theorem blue_deficit_between_color_ranges (h : Avoiding A) (i : V)
    {redMin redMax blueMin blueMax : ℤ}
    (hrmin : redMin ≤ redRowDeficit A i) (hrmax : redRowDeficit A i ≤ redMax)
    (hbmin : blueMin ≤ blueRowDeficit A i) (hbmax : blueRowDeficit A i ≤ blueMax) :
    let lo := max blueMin (rowDeficit A i - redMax)
    let hi := min blueMax (rowDeficit A i - redMin)
    lo + lo % 2 ≤ hi := by
  have htotal := red_add_blue_row_deficit h i
  have hparity := blue_row_deficit_mod_two h i
  dsimp only
  have hlo : max blueMin (rowDeficit A i - redMax) ≤ blueRowDeficit A i :=
    max_le hbmin (by omega)
  have hhi : blueRowDeficit A i ≤ min blueMax (rowDeficit A i - redMin) :=
    le_min hbmax (by omega)
  omega

theorem odd_deviation_has_odd_red_pair (h : Avoiding A) (i : V) (hi : dev A i % 2 = 1) :
    ∃ j ∈ neighbors A i, deficit A i j % 2 = 1 := by
  by_contra hn
  have hpair : ∀ j ∈ neighbors A i, (2 : ℤ) ∣ deficit A i j := by
    intro j hj
    have hne : deficit A i j % 2 ≠ 1 := fun he => hn ⟨j, hj, he⟩
    omega
  have hsum : (2 : ℤ) ∣ redRowDeficit A i := Finset.dvd_sum hpair
  have hred := red_row_deficit_mod_two h i
  omega

theorem pair_deficit_le_row (h : Avoiding A) (i j : V) :
    deficit A i j ≤ rowDeficit A i ∧ deficit A i j ≤ rowDeficit A j := by
  have hrow (u v : V) : deficit A u v ≤ ∑ k, deficit A u k :=
    Finset.single_le_sum (fun k _ => deficit_nonnegative h u k) (Finset.mem_univ v)
  exact ⟨hrow i j, (deficit_symm h.symm i j).le.trans (hrow j i)⟩

def redDeviationCount (A : V → V → ℤ) (i : V) (x : ℤ) : ℕ :=
  ((neighbors A i).filter (fun j => dev A j = x)).card

def redNeighborProfile (A : V → V → ℤ) (i : V) : Profile :=
  profileDeviations.map (fun x => (x, redDeviationCount A i x))

theorem red_deviation_count_available (h : Avoiding A) (i : V) (x : ℤ) :
    redDeviationCount A i x + (if dev A i = x then 1 else 0) ≤ deviationCount A x := by
  let chosen := (neighbors A i).filter (fun j => dev A j = x)
  let available := (Finset.univ : Finset V).filter (fun j => dev A j = x)
  have hsub : chosen ⊆ available := by
    intro j hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩
  change chosen.card + (if dev A i = x then 1 else 0) ≤ available.card
  by_cases hi : dev A i = x
  · have himem : i ∈ available := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
    have hnot : i ∉ chosen := by simp [chosen, neighbors, h.loopless]
    have hcard := Finset.card_le_card (Finset.insert_subset_iff.mpr ⟨himem, hsub⟩)
    rw [Finset.card_insert_of_notMem hnot] at hcard
    simpa only [hi, ite_true] using hcard
  · simpa only [hi, ite_false, Nat.add_zero] using Finset.card_le_card hsub

private theorem profile_bins_unique : profileDeviations.Nodup := by decide

private theorem deviation_has_bin (h : Avoiding A) (i : V) :
    dev A i ∈ profileDeviations.toFinset := by
  obtain ⟨hl, hh⟩ := dev_range h i
  simp [profileDeviations, nonzeroDeviations]
  omega

theorem sum_redNeighborProfile (h : Avoiding A) (i : V) (f : ℤ → ℤ) :
    profileTotal (redNeighborProfile A i) f = ∑ j, A i j * f (dev A j) := by
  have hfiber :
      profileTotal (redNeighborProfile A i) f = ∑ j ∈ neighbors A i, f (dev A j) := by
    rw [profileTotal, redNeighborProfile, List.map_map, ← List.sum_toFinset _ profile_bins_unique]
    rw [← Finset.sum_fiberwise_of_maps_to' (s := neighbors A i)
      (t := profileDeviations.toFinset) (g := dev A) (fun j _ => deviation_has_bin h j) f]
    simp [Function.comp_def, redDeviationCount]
  rw [hfiber, neighbors, Finset.sum_filter]
  exact Finset.sum_congr rfl (fun j _ => by
    rcases h.binary i j with hb | hr
    · simp [hb]
    · simp [hr])

/-- Every vertex supplies a state with the correct degree, row deficit and available neighbors. -/
theorem actual_red_neighbor_state (h : Avoiding A) (i : V) :
    (∀ x, redDeviationCount A i x + (if dev A i = x then 1 else 0) ≤ deviationCount A x) ∧
      profileTotal (redNeighborProfile A i) (fun _ => 1) = 16 + dev A i ∧
      rowDeficit A i = 2 + devSum A - 2 * dev A i - (dev A i)^2 -
        2 * profileTotal (redNeighborProfile A i) id := by
  refine ⟨red_deviation_count_available h i, ?_, ?_⟩
  · rw [sum_redNeighborProfile h]
    simp [dev, deg]
  · rw [sum_redNeighborProfile h, dev_row_identity]
    rfl

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.row_state_budget
#print axioms LeapsInBounds.Proofs.BookRamsey611.blue_deficit_between_color_ranges
#print axioms LeapsInBounds.Proofs.BookRamsey611.odd_deviation_has_odd_red_pair
#print axioms LeapsInBounds.Proofs.BookRamsey611.actual_red_neighbor_state
