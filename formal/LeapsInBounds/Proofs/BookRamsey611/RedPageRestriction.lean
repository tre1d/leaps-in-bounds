module

public import LeapsInBounds.Proofs.BookRamsey611.RedPageGeometry

@[expose] public section

/-!
# Restriction on red pages of a red edge with large deviation sum
-/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

private theorem red_degree_on_mono (h : Avoiding A) {s t : Finset V} (hst : s ⊆ t) (c : V) :
    redDegreeOn A s c ≤ redDegreeOn A t c :=
  Finset.sum_le_sum_of_subset_of_nonneg hst (fun x _ _ => entry_nonnegative h c x)

private theorem one_le_red_degree_on (h : Avoiding A) {s : Finset V} {c d : V}
    (hd : d ∈ s) (hcd : A c d = 1) : 1 ≤ redDegreeOn A s c := by
  have hl := red_degree_on_mono h (Finset.singleton_subset_iff.mpr hd) c
  simpa [redDegreeOn, hcd] using hl

private theorem two_le_red_degree_on (h : Avoiding A) {s : Finset V} {c d e : V}
    (hd : d ∈ s) (he : e ∈ s) (hde : d ≠ e)
    (hcd : A c d = 1) (hce : A c e = 1) : 2 ≤ redDegreeOn A s c := by
  have hsub : ({d, e} : Finset V) ⊆ s := by simp [Finset.insert_subset_iff, hd, he]
  have hl := red_degree_on_mono h hsub c
  simpa [redDegreeOn, hcd, hce, hde] using hl

private theorem blue_neighbor_of_blue_pair (h : Avoiding A) {a b u v : V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b)
    (hu : u ∈ redPages A a b) (hv : v ∈ redPages A a b) (huv : u ≠ v)
    (hb : A u v = 0) {c : V} (hc : c ∈ redPages A a b) :
    ∃ d ∈ redPages A a b, c ≠ d ∧ A c d = 0 := by
  by_contra hn
  have hcu : c ≠ u := by
    rintro rfl
    exact hn ⟨v, hv, huv, hb⟩
  have hcv : c ≠ v := by
    rintro rfl
    exact hn ⟨u, hu, Ne.symm huv, h.symm _ _ ▸ hb⟩
  have hr {d : V} (hd : d ∈ redPages A a b) (hcd : c ≠ d) : A d c = 1 := by
    rw [h.symm d c]
    rcases h.binary c d with hb' | hr'
    · exact (hn ⟨d, hd, hcd, hb'⟩).elim
    · exact hr'
  have hu' := one_le_red_degree_on h hc (hr hu hcu)
  have hv' := one_le_red_degree_on h hc (hr hv hcv)
  have hbound := blue_red_page_pair_bound h hab hu hv huv hb
  have hi := common_red_on_nonnegative h (mixedPages A a b) u v
  have ht := deficit_nonnegative h a b
  have hau := red_page_deficit_nonnegative h a b u
  have hav := red_page_deficit_nonnegative h a b v
  omega

private theorem red_degree_of_page_with_blue_neighbor (h : Avoiding A) {a b c d : V}
    (hab : A a b = 1) (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b)
    (hcd : c ≠ d) (hb : A c d = 0) :
    redDegreeOn A (redPages A a b) c ≤ 3 - (dev A a + dev A b) - deficit A a b := by
  have hbound := blue_red_page_pair_bound h hab hc hd hcd hb
  have hi := common_red_on_nonnegative h (mixedPages A a b) c d
  have hd' := red_degree_on_nonnegative h (redPages A a b) d
  have hac := red_page_deficit_nonnegative h a b c
  have had := red_page_deficit_nonnegative h a b d
  omega

private theorem four_red_neighborhood_bound (h : Avoiding A) (s : Finset V) (c d e f : V) :
    redDegreeOn A s c + redDegreeOn A s d + redDegreeOn A s e + redDegreeOn A s f -
        commonRedOn A s c d - commonRedOn A s c e - commonRedOn A s c f -
        commonRedOn A s d e - commonRedOn A s d f - commonRedOn A s e f ≤
      (s.card : ℤ) := by
  calc
    _ = ∑ x ∈ s, (A c x + A d x + A e x + A f x -
          A c x * A d x - A c x * A e x - A c x * A f x -
          A d x * A e x - A d x * A f x - A e x * A f x) := by
      simp only [redDegreeOn, commonRedOn, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ ≤ ∑ x ∈ s, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro x _
      rcases h.binary c x with hc | hc <;> rcases h.binary d x with hd | hd <;>
        rcases h.binary e x with he | he <;> rcases h.binary f x with hf | hf <;>
        norm_num [hc, hd, he, hf]
    _ = _ := by simp

private theorem four_blue_pages_impossible (h : Avoiding A) {a b : V} {s : Finset V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b)
    (hlarge : dev A a + dev A b + deficit A a b ≤ 3)
    (hsub : s ⊆ redPages A a b) (hcard : 4 ≤ s.card)
    (hblue : ∀ c ∈ s, ∀ d ∈ s, c ≠ d → A c d = 0) : False := by
  obtain ⟨q, hqs, hq⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨c, d, e, f, hcd, hce, hcf, hde, hdf, hef, rfl⟩ := Finset.card_eq_four.mp hq
  have hc : c ∈ s := hqs (by simp)
  have hd : d ∈ s := hqs (by simp)
  have he : e ∈ s := hqs (by simp)
  have hf : f ∈ s := hqs (by simp)
  have hsum := four_red_neighborhood_bound h (mixedPages A a b) c d e f
  rw [mixed_pages_red_degree h hab (hsub hc), mixed_pages_red_degree h hab (hsub hd),
    mixed_pages_red_degree h hab (hsub he), mixed_pages_red_degree h hab (hsub hf),
    mixed_pages_card h hab] at hsum
  have hbd {i j : V} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) :=
    blue_red_page_pair_bound h hab (hsub hi) (hsub hj) hij (hblue i hi j hj hij)
  have hcd' := hbd hc hd hcd
  have hce' := hbd hc he hce
  have hcf' := hbd hc hf hcf
  have hde' := hbd hd he hde
  have hdf' := hbd hd hf hdf
  have hef' := hbd he hf hef
  have hrc := red_degree_on_nonnegative h (redPages A a b) c
  have hrd := red_degree_on_nonnegative h (redPages A a b) d
  have hre := red_degree_on_nonnegative h (redPages A a b) e
  have hrf := red_degree_on_nonnegative h (redPages A a b) f
  have hac := red_page_deficit_nonnegative h a b c
  have had := red_page_deficit_nonnegative h a b d
  have hae := red_page_deficit_nonnegative h a b e
  have haf := red_page_deficit_nonnegative h a b f
  have ht := deficit_nonnegative h a b
  omega

private theorem deviation_cost_of_red_page_pair (h : Avoiding A) {a b c d : V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b)
    (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b) (hcd : A c d = 1) :
    43 ≤ deviationCost (dev A c) + deviationCost (dev A d) := by
  have hc' := one_le_red_degree_on h hd hcd
  have hd' := one_le_red_degree_on h hc (h.symm d c ▸ hcd)
  have hb := red_red_page_pair_bound h hab hc hd hcd
  have hac := red_page_deficit_nonnegative h a b c
  have had := red_page_deficit_nonnegative h a b d
  have ht := deficit_nonnegative h a b
  have hdev : dev A c + dev A d ≤ -5 := by omega
  unfold deviationCost
  have hcost : 42 < (3 * dev A c ^ 2 - dev A c) + (3 * dev A d ^ 2 - dev A d) := by
    nlinarith only [hdev, sq_nonneg (dev A c - dev A d), sq_nonneg (dev A c + dev A d + 5)]
  omega

private theorem no_two_disjoint_red_page_pairs (h : Avoiding A) {a b c d e f : V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b)
    (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b)
    (he : e ∈ redPages A a b) (hf : f ∈ redPages A a b)
    (hcd : A c d = 1) (hef : A e f = 1)
    (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) : False := by
  have hcost1 := deviation_cost_of_red_page_pair h hab hh hc hd hcd
  have hcost2 := deviation_cost_of_red_page_pair h hab hh he hf hef
  have hbudget := deviation_budget h
  have hl : (∑ x ∈ ({c, d, e, f} : Finset V), deviationCost (dev A x)) ≤
      ∑ x, deviationCost (dev A x) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun x _ _ =>
      deviationCost_nonnegative (dev A x))
  simp [red_ne h hcd, red_ne h hef, hce, hcf, hde, hdf] at hl
  omega

/-- Common red neighbors of a red edge with deviation sum at least two form a red clique. -/
theorem red_pages_clique (h : Avoiding A) {a b c d : V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b)
    (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b) (hcd : c ≠ d) : A c d = 1 := by
  rcases h.binary c d with hb | hr
  · exfalso
    have ht := deficit_nonnegative h a b
    have hrbound {x : V} (hx : x ∈ redPages A a b) :
        redDegreeOn A (redPages A a b) x ≤ 3 - (dev A a + dev A b) - deficit A a b := by
      obtain ⟨y, hy, hxy, hb'⟩ := blue_neighbor_of_blue_pair h hab hh hc hd hcd hb hx
      exact red_degree_of_page_with_blue_neighbor h hab hx hy hxy hb'
    have hlarge : dev A a + dev A b + deficit A a b ≤ 3 := by
      have hrc := red_degree_on_nonnegative h (redPages A a b) c
      have hbc := hrbound hc
      omega
    have hrmax {x : V} (hx : x ∈ redPages A a b) : redDegreeOn A (redPages A a b) x ≤ 1 := by
      have hu := hrbound hx
      omega
    have hcard := red_pages_card h hab
    by_cases hred : ∃ p ∈ redPages A a b, ∃ q ∈ redPages A a b, A p q = 1
    · obtain ⟨p, hp, q, hq, hpq⟩ := hred
      have hl := one_le_red_degree_on h hq hpq
      have hu := hrbound hp
      have hfcard : 4 ≤ ((redPages A a b).erase p).card := by
        rw [Finset.card_erase_of_mem hp]
        omega
      apply four_blue_pages_impossible h hab hh hlarge (Finset.erase_subset _ _) hfcard
      intro i hi j hj hij
      have hip := (Finset.mem_erase.mp hi).1
      have hjp := (Finset.mem_erase.mp hj).1
      have hi' := (Finset.mem_erase.mp hi).2
      have hj' := (Finset.mem_erase.mp hj).2
      rcases h.binary i j with hb' | hr'
      · exact hb'
      have hiq : i ≠ q := by
        rintro rfl
        have hqp : A i p = 1 := h.symm i p ▸ hpq
        have ht' := two_le_red_degree_on h hp hj' (Ne.symm hjp) hqp hr'
        have hu' := hrmax hi'
        omega
      have hjq : j ≠ q := by
        rintro rfl
        have hqp : A j p = 1 := h.symm j p ▸ hpq
        have hji : A j i = 1 := h.symm j i ▸ hr'
        have ht' := two_le_red_degree_on h hp hi' (Ne.symm hip) hqp hji
        have hu' := hrmax hj'
        omega
      exact (no_two_disjoint_red_page_pairs h hab hh hp hq hi' hj' hpq hr'
        (Ne.symm hip) (Ne.symm hjp) (Ne.symm hiq) (Ne.symm hjq)).elim
    · have hfour : 4 ≤ (redPages A a b).card := by omega
      apply four_blue_pages_impossible h hab hh hlarge (fun _ hx => hx) hfour
      intro i hi j hj _
      rcases h.binary i j with hb' | hr'
      · exact hb'
      · exact (hred ⟨i, hi, j, hj, hr'⟩).elim
  · exact hr

/-- A red page of an edge with deviation sum `h ≥ 2` has deviation at most `-2 - h`. -/
theorem red_page_deviation_bound (h : Avoiding A) {a b c : V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b)
    (hac : A a c = 1) (hbc : A b c = 1) :
    dev A c ≤ -2 - (dev A a + dev A b) := by
  have hc : c ∈ redPages A a b := mem_redPages.mpr ⟨hac, hbc⟩
  have hr : redDegreeOn A (redPages A a b) c = ((redPages A a b).card : ℤ) - 1 := by
    have hdeg : redDegreeOn A (redPages A a b) c =
        ∑ x ∈ redPages A a b, (if x = c then (0 : ℤ) else 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases he : x = c
      · subst x
        simp [h.loopless]
      · simp [he, red_pages_clique h hab hh hc hx (Ne.symm he)]
    rw [hdeg, ← Finset.sum_erase_add _ _ hc, ite_eq_left rfl, add_zero]
    have hsum : (∑ x ∈ (redPages A a b).erase c, if x = c then (0 : ℤ) else 1) =
        ∑ x ∈ (redPages A a b).erase c, (1 : ℤ) := by
      exact Finset.sum_congr rfl (fun x hx => ite_eq_right (Finset.mem_erase.mp hx).1)
    rw [hsum]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard := Finset.card_erase_add_one hc
    omega
  have hf := red_degree_on_le_card h (bluePages A a b) c
  rw [blue_pages_red_degree h hab hc, hr, red_pages_card h hab, blue_pages_card h hab] at hf
  have ha := red_page_deficit_nonnegative h a b c
  omega

/-- At deviation sum at least two, only vertices of deviation `-4` can be red pages. -/
private theorem red_page_count_le_neg_four_population (h : Avoiding A) {a b : V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b) :
    5 - deficit A a b ≤ (deviationCount A (-4) : ℤ) := by
  have hsub : redPages A a b ⊆ Finset.univ.filter (fun c => dev A c = -4) := by
    intro c hc
    obtain ⟨hac, hbc⟩ := mem_redPages.mp hc
    have hbound := red_page_deviation_bound h hab hh hac hbc
    have hl := (dev_range h c).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, by omega⟩
  have hcard : (redPages A a b).card ≤ deviationCount A (-4) := Finset.card_le_card hsub
  have heq := red_pages_card h hab
  omega

/-- At deviation sum strictly greater than two, a red edge has no red pages. -/
theorem red_high_sum_deficit_eq_five (h : Avoiding A) {a b : V}
    (hab : A a b = 1) (hh : 2 < dev A a + dev A b) : deficit A a b = 5 := by
  have hzero : redPages A a b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    obtain ⟨hac, hbc⟩ := mem_redPages.mp hc
    have hbound := red_page_deviation_bound h hab (le_of_lt hh) hac hbc
    have hl := (dev_range h c).1
    omega
  have heq := red_pages_card h hab
  simp [hzero] at heq
  omega

/-- The profile cap used when screening large-sum red pairs for possible deficits. -/
theorem red_high_sum_page_population (h : Avoiding A) {a b : V}
    (hab : A a b = 1) (hh : 2 ≤ dev A a + dev A b) :
    5 - deficit A a b ≤
      if dev A a + dev A b = 2 then
        profileTotal (profileOf A) (fun z => if z = -4 then 1 else 0)
      else 0 := by
  by_cases he : dev A a + dev A b = 2
  · rw [ite_eq_left he, sum_profileOf h, ← Finset.sum_filter]
    simpa [deviationCount] using red_page_count_le_neg_four_population h hab hh
  · rw [ite_eq_right he, red_high_sum_deficit_eq_five h hab (by omega)]
    norm_num

#print axioms red_page_deviation_bound
#print axioms red_high_sum_page_population
#print axioms red_high_sum_deficit_eq_five

end LeapsInBounds.Proofs.BookRamsey611
