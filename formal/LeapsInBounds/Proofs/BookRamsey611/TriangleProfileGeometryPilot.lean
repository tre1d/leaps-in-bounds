module

public import LeapsInBounds.Proofs.BookRamsey611.RedPageRestriction
public import LeapsInBounds.Proofs.BookRamsey611.StatePruning
public import LeapsInBounds.Proofs.BookRamsey611.TrianglePageBounds

@[expose] public section

/-! # The profile with six deviation-one vertices -/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

private theorem four_neighborhood_bound (h : Avoiding A) (s : Finset V) (c d e f : V) :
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

private theorem four_zero_pages_impossible (h : Avoiding A) {a b : V}
    (hab : A a b = 1) (hdev : dev A a + dev A b = 1) (ht : deficit A a b = 1)
    (hzero : ∀ c ∈ redPages A a b, dev A c = 0) : False := by
  have hcard := red_pages_card h hab
  have hfour : (redPages A a b).card = 4 := by omega
  have hpage {c : V} (hc : c ∈ redPages A a b) : redPageDeficit A a b c = 0 := by
    obtain ⟨hac, hbc⟩ := mem_redPages.mp hc
    have htriangle := red_triangle_deficit_bound h hab hac hbc
    have hn := red_page_deficit_nonnegative h a b c
    dsimp [redPageDeficit] at hn ⊢
    have hc' := hzero c hc
    omega
  have hblue {c d : V} (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b) :
      A c d = 0 := by
    rcases h.binary c d with hb | hr
    · exact hb
    · have hpair := red_red_page_pair_bound h hab hc hd hr
      rw [hzero c hc, hzero d hd, hdev, ht, hpage hc, hpage hd] at hpair
      have hdc := red_degree_on_nonnegative h (redPages A a b) c
      have hdd := red_degree_on_nonnegative h (redPages A a b) d
      omega
  have hredDegree {c : V} (hc : c ∈ redPages A a b) :
      redDegreeOn A (redPages A a b) c = 0 :=
    Finset.sum_eq_zero (fun _ hd => hblue hc hd)
  have hdegree {c : V} (hc : c ∈ redPages A a b) :
      redDegreeOn A (mixedPages A a b) c = 8 := by
    rw [mixed_pages_red_degree h hab hc, hredDegree hc, hpage hc]
    norm_num
  have hcommon {c d : V} (hc : c ∈ redPages A a b) (hd : d ∈ redPages A a b)
      (hne : c ≠ d) : commonRedOn A (mixedPages A a b) c d ≤ 1 := by
    have hp := blue_red_page_pair_bound h hab hc hd hne (hblue hc hd)
    norm_num [hdev, ht, hredDegree hc, hredDegree hd, hpage hc, hpage hd] at hp
    exact hp
  obtain ⟨c, d, e, f, hcd, hce, hcf, hde, hdf, hef, hset⟩ := Finset.card_eq_four.mp hfour
  have hc : c ∈ redPages A a b := by simp [hset]
  have hd : d ∈ redPages A a b := by simp [hset]
  have he : e ∈ redPages A a b := by simp [hset]
  have hf : f ∈ redPages A a b := by simp [hset]
  have hsum := four_neighborhood_bound h (mixedPages A a b) c d e f
  have hsize : ((mixedPages A a b).card : ℤ) = 23 := by
    rw [mixed_pages_card h hab]
    omega
  rw [hdegree hc, hdegree hd, hdegree he, hdegree hf, hsize] at hsum
  have hcd' := hcommon hc hd hcd
  have hce' := hcommon hc he hce
  have hcf' := hcommon hc hf hcf
  have hde' := hcommon hd he hde
  have hdf' := hcommon hd hf hdf
  have hef' := hcommon he hf hef
  omega

def zeroSixPositiveProfile : Profile :=
  [(-4, 0), (-3, 0), (-2, 0), (-1, 0), (1, 6), (2, 0), (3, 0), (4, 0), (5, 0), (0, 29)]

theorem zeroSixPositiveProfile_excluded (h : Avoiding A) :
    profileOf A ≠ zeroSixPositiveProfile := by
  intro hp
  have hclasses (i : V) : dev A i = 0 ∨ dev A i = 1 := by
    have hmem : dev A i ∈ profileDeviations := by
      obtain ⟨hl, hh⟩ := dev_range h i
      simp [profileDeviations, nonzeroDeviations]
      omega
    have hentry : (dev A i, deviationCount A (dev A i)) ∈ profileOf A :=
      List.mem_map.mpr ⟨_, hmem, rfl⟩
    rw [hp] at hentry
    simp only [zeroSixPositiveProfile, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
      at hentry
    have hpositive : 0 < deviationCount A (dev A i) := Finset.card_pos.mpr ⟨i, by simp⟩
    omega
  have hsum : devSum A = 6 := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    decide
  have hpage : profileTotal (profileOf A) (fun x => if x = -4 then 1 else 0) = 0 := by
    rw [hp]
    decide
  have hweighted (i : V) :
      (∑ j, A i j * dev A j) = (redDeviationCount A i 1 : ℤ) := by
    calc
      _ = ∑ j ∈ (neighbors A i).filter (fun j => dev A j = 1), (1 : ℤ) := by
        rw [neighbors, Finset.filter_filter, Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro j _
        rcases hclasses j with hj | hj
        · simp [hj]
        · rcases h.binary i j with hr | hr <;> simp [hj, hr]
      _ = _ := by simp [redDeviationCount]
  have hrow (i : V) :
      rowDeficit A i = 8 - 2 * dev A i - (dev A i)^2 - 2 * (redDeviationCount A i 1 : ℤ) := by
    rw [dev_row_identity, hsum, hweighted]
    ring
  have hcount {i j : V} (hj : dev A j = 1) (hr : A i j = 1) : 1 ≤ redDeviationCount A i 1 :=
    Finset.card_pos.mpr ⟨j, by simp [neighbors, hr, hj]⟩
  have hnoRed {i j : V} (hi : dev A i = 1) (hj : dev A j = 1) (hr : A i j = 1) :
      False := by
    have hcap := red_high_sum_page_population h hr (by omega)
    norm_num [hi, hj, hpage] at hcap
    have hdi := (pair_deficit_le_row h i j).1
    have hri := hrow i
    have hci := hcount hj hr
    norm_num [hi] at hri
    omega
  have hrowPositive {i : V} (hi : dev A i = 1) : rowDeficit A i = 5 := by
    have hzero : redDeviationCount A i 1 = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hj' : A i j = 1 ∧ dev A j = 1 := by simpa [neighbors] using hj
      exact hnoRed hi hj'.2 hj'.1
    norm_num [hrow, hi, hzero]
  have hmem : (1, 6) ∈ profileOf A := by rw [hp]; decide
  obtain ⟨i, hi⟩ := positive_profile_bin_occurs hmem (by decide)
  obtain ⟨j, hj, ht⟩ := odd_deviation_has_odd_red_pair h i (by norm_num [hi])
  have hr : A i j = 1 := by simpa [neighbors] using hj
  have hr' := (h.symm j i).trans hr
  have hjz : dev A j = 0 := by
    rcases hclasses j with hz | ho
    · exact hz
    · exact (hnoRed hi ho hr).elim
  have hbound := pair_deficit_bound h (red_ne h hr')
  have habs := neg_le_abs ((dev A j - dev A i) *
    (1 - (3 + dev A j + dev A i) * signMatrix A j i + 2 * deficit A j i))
  norm_num [hi, hjz, signMatrix_offdiag A (red_ne h hr'), hr'] at hbound habs
  have hci := hcount hi hr'
  have hri := hrowPositive hi
  have hrj := hrow j
  have hnon := deficit_nonnegative h j i
  rw [deficit_symm h.symm i j] at ht
  norm_num [hjz] at hrj
  have hdeficit : deficit A j i = 1 := by omega
  apply four_zero_pages_impossible h hr' (by omega) hdeficit
  intro k hk
  rcases hclasses k with hkz | hko
  · exact hkz
  · exact (hnoRed hi hko (mem_redPages.mp hk).2).elim

#print axioms zeroSixPositiveProfile_excluded

end LeapsInBounds.Proofs.BookRamsey611
