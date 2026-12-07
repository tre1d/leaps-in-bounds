module

public import LeapsInBounds.Proofs.BookRamsey611.PairBudget

@[expose] public section

/-!
# Pair budgets conditioned on the pair's color

Once the color of `ij` is fixed, the remaining red degree at `i` is known.
Excluding both endpoints sharpens the bounds on the weighted neighbor sum and
hence on the row deficit. Both rows must meet these bounds while sharing the
parity budget and paying for the same pair deficit.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def colorValue (red : Bool) : ℤ := if red then 1 else 0

private theorem actual_color_value (h : Avoiding A) (i j : V) :
    colorValue (decide (A i j = 1)) = A i j := by
  rcases h.binary i j with hc | hc <;> simp [colorValue, hc]

private theorem sum_without_pair (f : V → ℤ) {i j : V} (hne : i ≠ j) :
    (∑ k ∈ (Finset.univ.erase i).erase j, f k) = (∑ k, f k) - f i - f j := by
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
  have he : (∑ k ∈ (Finset.univ.erase i).erase j, f k) + f j + f i = ∑ k, f k := by
    rw [Finset.sum_erase_add _ _ hj, Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  omega

def conditionalRowBase (total x y r : ℤ) : ℤ :=
  2 + total - 2 * x - x ^ 2 - 2 * r * y

def conditionalThreshold (p : Profile) (x y r base t : ℤ) : ℤ × ℤ :=
  let lowerWeight := t * (16 + x - r) + profileTotal p (fun z => min 0 (z - t)) -
    min 0 (x - t) - min 0 (y - t)
  let upperWeight := t * (16 + x - r) + profileTotal p (fun z => max 0 (z - t)) -
    max 0 (x - t) - max 0 (y - t)
  (base - 2 * upperWeight, base - 2 * lowerWeight)

private theorem conditional_threshold_contains (h : Avoiding A) {i j : V} (hne : i ≠ j)
    (t : ℤ) :
    let base := conditionalRowBase (devSum A) (dev A i) (dev A j) (A i j)
    let bounds := conditionalThreshold (profileOf A) (dev A i) (dev A j) (A i j) base t
    bounds.1 ≤ rowDeficit A i ∧ rowDeficit A i ≤ bounds.2 := by
  let remaining := (Finset.univ.erase i).erase j
  have hlow (k : V) : min 0 (dev A k - t) ≤ A i k * (dev A k - t) := by
    rcases h.binary i k with hc | hc <;> simp [hc]
  have hhigh (k : V) : A i k * (dev A k - t) ≤ max 0 (dev A k - t) := by
    rcases h.binary i k with hc | hc <;> simp [hc]
  have hl := Finset.sum_le_sum (s := remaining) (fun k _ => hlow k)
  have hu := Finset.sum_le_sum (s := remaining) (fun k _ => hhigh k)
  have hshift : (∑ k ∈ remaining, A i k * (dev A k - t)) =
      (∑ k, A i k * dev A k) - A i j * dev A j - t * (16 + dev A i - A i j) := by
    simp only [remaining, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      sum_without_pair _ hne, h.loopless, zero_mul, sub_zero]
    change (∑ k, A i k * dev A k) - deg A i * t - _ = _
    unfold dev
    ring
  rw [hshift, show remaining = (Finset.univ.erase i).erase j from rfl, sum_without_pair _ hne] at hl hu
  simp only [conditionalThreshold, conditionalRowBase, sum_profileOf h, dev_row_identity]
  constructor <;> linarith

def intersectRows (a b : ℤ × ℤ) : ℤ × ℤ :=
  (max a.1 b.1, min a.2 b.2)

private theorem intersects_contain (v : ℤ) (bounds : ℤ → ℤ × ℤ)
    (steps : List ℤ) (initial : ℤ × ℤ)
    (hinit : initial.1 ≤ v ∧ v ≤ initial.2)
    (hstep : ∀ t, t ∈ steps → (bounds t).1 ≤ v ∧ v ≤ (bounds t).2) :
    let window := steps.foldl (fun w t => intersectRows w (bounds t)) initial
    window.1 ≤ v ∧ v ≤ window.2 := by
  induction steps generalizing initial with
  | nil => exact hinit
  | cons t ts ih =>
    obtain ⟨hl, hh⟩ := hstep t List.mem_cons_self
    simp only [List.foldl_cons]
    exact ih _ ⟨max_le hinit.1 hl, le_min hinit.2 hh⟩
      (fun s hs => hstep s (List.mem_cons_of_mem _ hs))

/-- The row interval after reserving parity and excluding both pair endpoints. -/
def conditionalRowWindow (p : Profile) (x y : ℤ) (red : Bool) : ℤ × ℤ :=
  let spare := profileDeficitBudget p - profileOddCount p
  let r := colorValue red
  let base := conditionalRowBase (profileTotal p id) x y r
  profileDeviations.foldl
    (fun w t => intersectRows w (conditionalThreshold p x y r base t))
    (x % 2, spare + x % 2)

theorem conditionalRowWindow_contains (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    let window := conditionalRowWindow (profileOf A) (dev A i) (dev A j) (decide (A i j = 1))
    window.1 ≤ rowDeficit A i ∧ rowDeficit A i ≤ window.2 := by
  simp only [conditionalRowWindow, actual_color_value h, profileDeficitBudget_eq h,
    profileOddCount_eq h, sum_profileOf h, id_eq]
  exact intersects_contain _ _ _ _
    ⟨vertex_parity_le_row_deficit h i, row_deficit_le_budget_after_parity h i⟩
    (fun t _ => conditional_threshold_contains h hne t)

private theorem pair_deficit_le_color_cap (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    deficit A i j ≤ (if decide (A i j = 1) then 5 else 10 : ℤ) := by
  have common_nonnegative (C : V → V → ℤ) (hn : ∀ a b, 0 ≤ C a b) : 0 ≤ common C i j :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hn i k) (hn k j))
  rcases h.binary i j with hb | hr
  · have hc := blue_common h i j hne hb
    have hblue (a b : V) : 0 ≤ blueAdj A a b := by
      by_cases he : a = b
      · simp [blueAdj, he]
      · rcases h.binary a b with hab | hab <;> simp [blueAdj, he, hab]
    have hn := common_nonnegative (blueAdj A) hblue
    norm_num [hb]
    omega
  · have hc := red_common h i j hr
    have hn := common_nonnegative A (entry_nonnegative h)
    norm_num [hr]
    omega

private theorem pair_deficit_le_row (h : Avoiding A) (i j : V) :
    deficit A i j ≤ rowDeficit A i :=
  Finset.single_le_sum (fun k _ => deficit_nonnegative h i k) (Finset.mem_univ j)

def conditionalPairCost (x y : ℤ) (red : Bool) (t : ℤ) : ℤ :=
  2 * t + |(x - y) * (1 - (3 + x + y) * (1 - 2 * colorValue red) + 2 * t)|

/-- Test whether the two row intervals and the pair deficit permit the given color. -/
def conditionalColorOK (p : Profile) (x y : ℤ) (red : Bool) : Bool :=
  let wx := conditionalRowWindow p x y red
  let wy := conditionalRowWindow p y x red
  let bound := min (wx.2 + wy.2) (pairAllowance p x y)
  decide (wx.1 ≤ wx.2 ∧ wy.1 ≤ wy.2 ∧ wx.1 + wy.1 ≤ bound) &&
    (List.range 11).any fun n =>
      let t : ℤ := n
      decide (t ≤ wx.2 ∧ t ≤ wy.2 ∧ t ≤ (if red then 5 else 10 : ℤ) ∧
        conditionalPairCost x y red t ≤ bound)

theorem conditionalColorOK_of_avoiding (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    conditionalColorOK (profileOf A) (dev A i) (dev A j) (decide (A i j = 1)) = true := by
  let red := decide (A i j = 1)
  let wx := conditionalRowWindow (profileOf A) (dev A i) (dev A j) red
  let wy := conditionalRowWindow (profileOf A) (dev A j) (dev A i) red
  let bound := min (wx.2 + wy.2) (pairAllowance (profileOf A) (dev A i) (dev A j))
  have hi : wx.1 ≤ rowDeficit A i ∧ rowDeficit A i ≤ wx.2 :=
    conditionalRowWindow_contains h hne
  have hj : wy.1 ≤ rowDeficit A j ∧ rowDeficit A j ≤ wy.2 := by
    simpa only [wy, red, h.symm j i] using conditionalRowWindow_contains h hne.symm
  have hb : rowDeficit A i + rowDeficit A j ≤ bound := by
    apply le_min (add_le_add hi.2 hj.2)
    simpa only [pairAllowance, profileDeficitBudget_eq h, profileOddCount_eq h] using
      pair_row_budget h hne
  have ht := pair_deficit_le_color_cap h hne
  have hnat : ((deficit A i j).toNat : ℤ) = deficit A i j :=
    Int.toNat_of_nonneg (deficit_nonnegative h i j)
  have hrange : (deficit A i j).toNat ∈ List.range 11 := by
    apply List.mem_range.mpr
    have hten : deficit A i j ≤ 10 := ht.trans (by split <;> decide)
    omega
  have hcost : conditionalPairCost (dev A i) (dev A j) red (deficit A i j) ≤ bound := by
    have hp := (pair_deficit_bound h hne).trans hb
    simpa only [conditionalPairCost, red, actual_color_value h, signMatrix_offdiag A hne] using hp
  change (decide (wx.1 ≤ wx.2 ∧ wy.1 ≤ wy.2 ∧ wx.1 + wy.1 ≤ bound) &&
    (List.range 11).any (fun n => decide ((n : ℤ) ≤ wx.2 ∧ (n : ℤ) ≤ wy.2 ∧
      (n : ℤ) ≤ (if red then 5 else 10 : ℤ) ∧
      conditionalPairCost (dev A i) (dev A j) red n ≤ bound))) = true
  rw [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
  refine ⟨⟨hi.1.trans hi.2, hj.1.trans hj.2, (add_le_add hi.1 hj.1).trans hb⟩,
      (deficit A i j).toNat, hrange, ?_⟩
  rw [decide_eq_true_eq, hnat]
  have hjDeficit : deficit A i j ≤ rowDeficit A j := by
    rw [deficit_symm h.symm i j]
    exact pair_deficit_le_row h j i
  exact ⟨(pair_deficit_le_row h i j).trans hi.2, hjDeficit.trans hj.2, ht, hcost⟩

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.conditionalRowWindow_contains
#print axioms LeapsInBounds.Proofs.BookRamsey611.conditionalColorOK_of_avoiding
