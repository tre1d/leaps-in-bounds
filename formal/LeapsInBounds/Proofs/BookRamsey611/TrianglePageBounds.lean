module

public import LeapsInBounds.Proofs.BookRamsey611.BookRamsey611

@[expose] public section

/-!
# A profile bound on the red pages of a red edge

Every red page has a degree deviation bounded by the endpoint deviations and
the pair deficit. Thus the profile must have enough vertices below that bound.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

theorem red_triangle_deficit_bound (h : Avoiding A) {i j k : V}
    (hij : A i j = 1) (hik : A i k = 1) (hjk : A j k = 1) :
    dev A i + dev A j + dev A k + deficit A i j + deficit A i k + deficit A j k ≤ 2 := by
  have hterm (v : V) : A i v + A j v + A k v -
      (A i v * A v j + A i v * A v k + A j v * A v k) ≤ 1 := by
    rw [h.symm v j, h.symm v k]
    rcases h.binary i v with hi | hi <;> rcases h.binary j v with hj | hj <;>
      rcases h.binary k v with hk | hk <;> norm_num [hi, hj, hk]
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hterm v)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at htotal
  change deg A i + deg A j + deg A k - (common A i j + common A i k + common A j k) ≤ 35
    at htotal
  rw [red_common h i j hij, red_common h i k hik, red_common h j k hjk] at htotal
  unfold dev
  linarith

def redPagePopulation (p : Profile) (x y t : ℤ) : ℤ :=
  let threshold := 2 - x - y - t
  profileTotal p (fun z => if z ≤ threshold then 1 else 0) -
    (if x ≤ threshold then 1 else 0) - (if y ≤ threshold then 1 else 0)

theorem red_page_population_bound (h : Avoiding A) {i j : V} (hr : A i j = 1) :
    5 - deficit A i j ≤
      redPagePopulation (profileOf A) (dev A i) (dev A j) (deficit A i j) := by
  let threshold := 2 - dev A i - dev A j - deficit A i j
  let present (v : V) : ℤ := if dev A v ≤ threshold then 1 else 0
  have hnon (v : V) : 0 ≤ present v := by unfold present; split <;> decide
  have hne := red_ne h hr
  have hterm (v : V) : A i v * A v j + (if v = i then present i else 0) +
      (if v = j then present j else 0) ≤ present v := by
    by_cases hvi : v = i
    · subst v
      simp [h.loopless, hne]
    by_cases hvj : v = j
    · subst v
      simp [h.loopless, hne.symm]
    simp only [hvi, hvj, ite_false, add_zero]
    rcases h.binary i v with hb | hi
    · simpa only [hb, zero_mul] using hnon v
    rcases h.binary v j with hb | hj
    · simpa only [hb, mul_zero] using hnon v
    have htriangle := red_triangle_deficit_bound h hr hi ((h.symm j v).trans hj)
    have hv : dev A v ≤ threshold := by
      dsimp [threshold]
      linarith [deficit_nonnegative h i v, deficit_nonnegative h j v]
    simp [hi, hj, present, hv]
  have htotal := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hterm v)
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at htotal
  change common A i j + present i + present j ≤ ∑ v, present v at htotal
  rw [red_common h i j hr] at htotal
  rw [redPagePopulation, sum_profileOf h]
  change 5 - deficit A i j ≤ (∑ v, present v) - present i - present j
  linarith

#print axioms red_triangle_deficit_bound
#print axioms red_page_population_bound

end LeapsInBounds.Proofs.BookRamsey611
