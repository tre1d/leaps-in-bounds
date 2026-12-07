module

public import LeapsInBounds.Proofs.BookRamsey611.TrianglePageBounds
public import LeapsInBounds.Proofs.BookRamsey611.RedPageRestriction

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def pairRedPageCount (x y : ℤ) (red : Bool) (t : ℤ) : ℤ :=
  if red then 5 - t else 9 + x + y - t

def pairBluePageCount (x y : ℤ) (red : Bool) (t : ℤ) : ℤ :=
  if red then 8 - x - y - t else 10 - t

abbrev PageWeights := ℤ → ℤ → Bool → Bool → ℤ

def pageChargeAt (A : V → V → ℤ) (w : PageWeights) (i j k : V) : ℤ :=
  let r := decide (A i j = 1)
  A i k * A j k * w (dev A i) (dev A j) r true +
    blueAdj A i k * blueAdj A j k * w (dev A i) (dev A j) r false

theorem pageChargeAt_endpoint (h : Avoiding A) (w : PageWeights) (i j : V) :
    pageChargeAt A w i j i = 0 ∧ pageChargeAt A w i j j = 0 := by
  simp [pageChargeAt, blueAdj, h.loopless]

theorem pair_page_counts (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    let red := decide (A i j = 1)
    common A i j = pairRedPageCount (dev A i) (dev A j) red (deficit A i j) ∧
      common (blueAdj A) i j = pairBluePageCount (dev A i) (dev A j) red (deficit A i j) := by
  rcases h.binary i j with hb | hr
  · simp only [hb, zero_ne_one, decide_false, pairRedPageCount, pairBluePageCount, Bool.false_eq_true,
      ite_false]
    exact ⟨blue_pair_red_common i j hne hb, blue_common h i j hne hb⟩
  · simp only [hr, decide_true, pairRedPageCount, pairBluePageCount, ite_true]
    have hc := red_common h i j hr
    refine ⟨hc, ?_⟩
    rw [blue_common_on_pair h i j hne, hc, hr]
    unfold dev
    ring

theorem pageChargeAt_sum (h : Avoiding A) (w : PageWeights) {i j : V} (hne : i ≠ j) :
    let red := decide (A i j = 1)
    let t := deficit A i j
    (∑ k, pageChargeAt A w i j k) =
      pairRedPageCount (dev A i) (dev A j) red t * w (dev A i) (dev A j) red true +
      pairBluePageCount (dev A i) (dev A j) red t * w (dev A i) (dev A j) red false := by
  obtain ⟨hred, hblue⟩ := pair_page_counts h hne
  dsimp only
  rw [← hred, ← hblue]
  simp only [pageChargeAt, Finset.sum_add_distrib, ← Finset.sum_mul, common]
  have hbs (k : V) : blueAdj A j k = blueAdj A k j := by
    simp [blueAdj, eq_comm, h.symm j k]
  congr 1 <;> congr 1 <;> apply Finset.sum_congr rfl <;> intro k hk
  · rw [h.symm j k]
  · rw [hbs k]

/-- The two red-triangle exclusions used in the saved integer certificates. -/
theorem red_triangle_certificate_conditions (h : Avoiding A) {i j k : V}
    (hmin : ∀ v, -3 ≤ dev A v) (hij : A i j = 1) (hik : A i k = 1) (hjk : A j k = 1) :
    dev A i + dev A j + dev A k ≤ 2 ∧
      ¬ (dev A i = 1 ∧ dev A j = 1) ∧
      ¬ (dev A i = 1 ∧ dev A k = 1) ∧ ¬ (dev A j = 1 ∧ dev A k = 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [red_triangle_deficit_bound h hij hik hjk, deficit_nonnegative h i j,
      deficit_nonnegative h i k, deficit_nonnegative h j k]
  · rintro ⟨hi, hj⟩
    have hc := red_page_deviation_bound h hij (by omega) hik hjk
    have hlow := hmin k
    omega
  · rintro ⟨hi, hk⟩
    have hc := red_page_deviation_bound h hik (by omega) hij ((h.symm k j).trans hjk)
    have hlow := hmin j
    omega
  · rintro ⟨hj, hk⟩
    have hc := red_page_deviation_bound h hjk (by omega) ((h.symm j i).trans hij) ((h.symm k i).trans hik)
    have hlow := hmin i
    omega

#print axioms pageChargeAt_sum
#print axioms red_triangle_certificate_conditions

end LeapsInBounds.Proofs.BookRamsey611
