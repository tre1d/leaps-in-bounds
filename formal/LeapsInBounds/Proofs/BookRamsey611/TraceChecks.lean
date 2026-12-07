module

public import LeapsInBounds.Proofs.BookRamsey611.StatePruning
public import LeapsInBounds.Proofs.BookRamsey611.TrianglePageBounds

@[expose] public section

/-!
# Sound tests for removing an interval of row states

The checker uses only necessary conditions on a fixed vertex and its
neighbors. It can therefore discard an interval without losing a real state.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

structure RowPairRule where
  /-- Test a pair using the current row deficit and the other row's upper bound. -/
  allows (p : Profile) (x y d u : ℤ) (red : Bool) (t : ℤ) : Bool
  sound : ∀ {B : V → V → ℤ}, Avoiding B → ∀ {i j : V}, i ≠ j →
    ∀ u, rowDeficit B j ≤ u →
    allows (profileOf B) (dev B i) (dev B j) (rowDeficit B i) u
      (decide (B i j = 1)) (deficit B i j) = true

def ordinaryPairRule : RowPairRule where
  allows _ _ _ _ _ _ _ := true
  sound := by intros; rfl

def trianglePairRule : RowPairRule where
  allows p x y _ _ red t := if red then decide (5 - t ≤ redPagePopulation p x y t) else true
  sound := by
    intro B h i j _ _ _
    rcases h.binary i j with hb | hr
    · simp [hb]
    · simp [hr, red_page_population_bound h hr]

def pairDeficitFits (x y d u : ℤ) (red : Bool) (t : ℤ) : Bool :=
  let sign : ℤ := if red then -1 else 1
  let cap := if red then 5 else min 10 (9 + x + y)
  decide (t ≤ d ∧ t ≤ u ∧ t ≤ cap ∧
    2 * t + |(x-y) * (1 - (3+x+y)*sign + 2*t)| ≤ d+u)

def rowColorPossible (rule : RowPairRule) (p : Profile) (x y d u : ℤ) (red : Bool) : Bool :=
  (List.range 11).any fun n => pairDeficitFits x y d u red n && rule.allows p x y d u red n

def rowOddRedPossible (rule : RowPairRule) (p : Profile) (x y d u : ℤ) : Bool :=
  ([1, 3, 5] : List ℕ).any fun n => pairDeficitFits x y d u true n && rule.allows p x y d u true n

set_option maxHeartbeats 1200000 in
theorem pairDeficitFits_actual (h : Avoiding A) {i j : V} (hne : i ≠ j) (u : ℤ)
    (hu : rowDeficit A j ≤ u) :
    pairDeficitFits (dev A i) (dev A j) (rowDeficit A i) u (decide (A i j = 1))
      (deficit A i j) = true := by
  have hrange := pair_deficit_le_row h i j
  have hsum : rowDeficit A i + rowDeficit A j ≤ rowDeficit A i + u := by omega
  have hcost := (pair_deficit_bound h hne).trans hsum
  have hcommonNonneg (C : V → V → ℤ) (hc : ∀ a b, 0 ≤ C a b) : 0 ≤ common C i j :=
    Finset.sum_nonneg (fun k _ => mul_nonneg (hc i k) (hc k j))
  have hblueNonneg (a b : V) : 0 ≤ blueAdj A a b := by
    by_cases hab : a = b
    · simp [blueAdj, hab]
    · rcases h.binary a b with ha | ha <;> simp [blueAdj, hab, ha]
  have hcap : deficit A i j ≤ (if (decide (A i j = 1) : Bool) then 5
      else min 10 (9 + dev A i + dev A j)) := by
    rcases h.binary i j with hb | hr
    · have h1 := blue_common h i j hne hb
      have h2 := blue_pair_red_common i j hne hb
      have hn1 := hcommonNonneg (blueAdj A) hblueNonneg
      have hn2 := hcommonNonneg A (entry_nonnegative h)
      simp [hb]
      omega
    · have h1 := red_common h i j hr
      have hn1 := hcommonNonneg A (entry_nonnegative h)
      simp [hr]
      omega
  simp only [pairDeficitFits, decide_eq_true_eq]
  refine ⟨hrange.1, hrange.2.trans hu, by simpa only [decide_eq_true_eq] using hcap, ?_⟩
  rw [signMatrix_offdiag A hne] at hcost
  rcases h.binary i j with ha | ha
  · norm_num [ha] at hcost ⊢
    exact hcost
  · norm_num [ha] at hcost ⊢
    exact hcost

theorem rowColorPossible_actual (rule : RowPairRule) (h : Avoiding A) {i j : V} (hne : i ≠ j) (u : ℤ)
    (hu : rowDeficit A j ≤ u) :
    rowColorPossible rule (profileOf A) (dev A i) (dev A j) (rowDeficit A i) u
      (decide (A i j = 1)) = true := by
  have hfit := pairDeficitFits_actual h hne u hu
  have hparams := hfit
  simp only [pairDeficitFits, decide_eq_true_eq] at hparams
  have hcap := hparams.2.2.1
  have hcapTen : deficit A i j ≤ 10 := by
    split at hcap
    · omega
    · exact hcap.trans (min_le_left _ _)
  have hnat := Int.toNat_of_nonneg (deficit_nonnegative h i j)
  apply List.any_eq_true.mpr
  refine ⟨(deficit A i j).toNat, List.mem_range.mpr (by omega), ?_⟩
  rw [hnat, hfit, rule.sound h hne u hu]
  rfl

theorem rowOddRedPossible_actual (rule : RowPairRule) (h : Avoiding A) {i j : V} (hne : i ≠ j) (u : ℤ)
    (hu : rowDeficit A j ≤ u) (hred : A i j = 1) (hodd : deficit A i j % 2 = 1) :
    rowOddRedPossible rule (profileOf A) (dev A i) (dev A j) (rowDeficit A i) u = true := by
  have hfit : pairDeficitFits (dev A i) (dev A j) (rowDeficit A i) u true (deficit A i j) = true := by
    simpa [hred] using pairDeficitFits_actual h hne u hu
  have hparams := hfit
  simp only [pairDeficitFits, decide_eq_true_eq] at hparams
  have hcap : deficit A i j ≤ 5 := by simpa using hparams.2.2.1
  have hnat := Int.toNat_of_nonneg (deficit_nonnegative h i j)
  apply List.any_eq_true.mpr
  refine ⟨(deficit A i j).toNat, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  · have hallow : rule.allows (profileOf A) (dev A i) (dev A j) (rowDeficit A i) u
        true (deficit A i j) = true := by
      simpa [hred] using rule.sound h hne u hu
    rw [hnat, hfit, hallow]
    rfl

def otherTotal (p : Profile) (x : ℤ) (f : ℤ → ℤ) : ℤ :=
  profileTotal p f - f x

theorem otherTotal_real (h : Avoiding A) (i : V) (f : ℤ → ℤ) :
    otherTotal (profileOf A) (dev A i) f =
      ∑ j ∈ (Finset.univ : Finset V).erase i, f (dev A j) := by
  rw [otherTotal, sum_profileOf h]
  have hs := Finset.sum_erase_add (Finset.univ : Finset V)
    (fun j => f (dev A j)) (Finset.mem_univ i)
  omega

def lowMark (red blue : Bool) (z : ℤ) : ℤ :=
  if blue then (if red then min 0 z else 0) else z

def highMark (red blue : Bool) (z : ℤ) : ℤ :=
  if red then (if blue then max 0 z else z) else 0

theorem marked_row_bounds (rule : RowPairRule) (h : Avoiding A) (i : V) (upper : ℤ → ℤ)
    (hub : ∀ j, rowDeficit A j ≤ upper (dev A j)) (weight : ℤ → ℤ) :
    let red (y : ℤ) := rowColorPossible rule (profileOf A) (dev A i) y (rowDeficit A i) (upper y) true
    let blue (y : ℤ) := rowColorPossible rule (profileOf A) (dev A i) y (rowDeficit A i) (upper y) false
    let actual := ∑ j, A i j * weight (dev A j)
    otherTotal (profileOf A) (dev A i) (fun y => lowMark (red y) (blue y) (weight y)) ≤ actual ∧
    actual ≤ otherTotal (profileOf A) (dev A i) (fun y => highMark (red y) (blue y) (weight y)) := by
  let others := (Finset.univ : Finset V).erase i
  have hsum : (∑ j ∈ others, A i j * weight (dev A j)) =
      ∑ j, A i j * weight (dev A j) := by
    simp [others, h.loopless]
  dsimp only
  rw [otherTotal_real h, otherTotal_real h, ← hsum]
  constructor <;> apply Finset.sum_le_sum <;> intro j hj
  all_goals
    have hne := Ne.symm (Finset.mem_erase.mp hj).1
    have hgood := rowColorPossible_actual rule h hne (upper (dev A j)) (hub j)
    rcases h.binary i j with ha | ha
    · norm_num [ha] at hgood
      cases hm : rowColorPossible rule (profileOf A) (dev A i) (dev A j) (rowDeficit A i) (upper (dev A j)) true <;>
        simp [lowMark, highMark, ha, hgood]
    · norm_num [ha] at hgood
      cases hm : rowColorPossible rule (profileOf A) (dev A i) (dev A j) (rowDeficit A i) (upper (dev A j)) false <;>
        simp [lowMark, highMark, ha, hgood]

theorem row_has_no_blocked_class (rule : RowPairRule) (h : Avoiding A) (i : V) (upper : ℤ → ℤ)
    (hub : ∀ j, rowDeficit A j ≤ upper (dev A j)) :
    let d := rowDeficit A i
    let x := dev A i
    otherTotal (profileOf A) x
      (fun y => if rowColorPossible rule (profileOf A) x y d (upper y) true ||
        rowColorPossible rule (profileOf A) x y d (upper y) false then 0 else 1) = 0 := by
  dsimp only
  rw [otherTotal_real h]
  apply Finset.sum_eq_zero
  intro j hj
  have hne := Ne.symm (Finset.mem_erase.mp hj).1
  have hgood := rowColorPossible_actual rule h hne (upper (dev A j)) (hub j)
  rcases h.binary i j with ha | ha
  · norm_num [ha] at hgood
    simp [hgood]
  · norm_num [ha] at hgood
    simp [hgood]

theorem row_has_odd_red_option (rule : RowPairRule) (h : Avoiding A) (i : V) (upper : ℤ → ℤ)
    (hub : ∀ j, rowDeficit A j ≤ upper (dev A j)) (hi : dev A i % 2 = 1) :
    0 < otherTotal (profileOf A) (dev A i)
      (fun y => if rowOddRedPossible rule (profileOf A) (dev A i) y (rowDeficit A i) (upper y)
        then 1 else 0) := by
  obtain ⟨j, hj, hodd⟩ := odd_deviation_has_odd_red_pair h i hi
  have hred : A i j = 1 := (Finset.mem_filter.mp hj).2
  have hne : i ≠ j := by
    intro he
    subst j
    simp [h.loopless] at hred
  have hgood := rowOddRedPossible_actual rule h hne _ (hub j) hred hodd
  let mark (y : ℤ) : ℤ :=
    if rowOddRedPossible rule (profileOf A) (dev A i) y (rowDeficit A i) (upper y) then 1 else 0
  have hmark : mark (dev A j) = 1 := by simp [mark, hgood]
  rw [otherTotal_real h]
  apply lt_of_lt_of_le (show (0 : ℤ) < 1 by decide)
  change 1 ≤ ∑ k ∈ (Finset.univ : Finset V).erase i, mark (dev A k)
  rw [← hmark]
  exact Finset.single_le_sum (f := fun k => mark (dev A k)) (fun k _ => by unfold mark; split <;> decide)
    (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ j⟩)

abbrev RowBounds := ℤ → ℤ × ℤ

inductive RowCutReason where
  | initialWeight (threshold : ℤ)
  | budget
  | blocked
  | degree
  | weight (threshold : ℤ)
  | oddRed

def availableRed (rule : RowPairRule) (p : Profile) (bounds : RowBounds) (x d y : ℤ) : Bool :=
  rowColorPossible rule p x y d (bounds y).2 true

def availableBlue (rule : RowPairRule) (p : Profile) (bounds : RowBounds) (x d y : ℤ) : Bool :=
  rowColorPossible rule p x y d (bounds y).2 false

def rowBase (p : Profile) (x : ℤ) : ℤ :=
  2 + profileTotal p id - 2 * x - x^2

def rowCutRejects (rule : RowPairRule) (p : Profile) (b : RowBounds) (x d : ℤ) : RowCutReason → Bool
  | .initialWeight t =>
    let lo := t * (16 + x) + otherTotal p x (fun y => min 0 (y-t))
    let hi := t * (16 + x) + otherTotal p x (fun y => max 0 (y-t))
    decide (d < rowBase p x - 2*hi ∨ rowBase p x - 2*lo < d)
  | .budget =>
    decide (profileDeficitBudget p < d - (b x).1 + profileTotal p (fun y => (b y).1))
  | .blocked =>
    decide (otherTotal p x (fun y => if availableRed rule p b x d y || availableBlue rule p b x d y
      then 0 else 1) ≠ 0)
  | .degree =>
    let low y := lowMark (availableRed rule p b x d y) (availableBlue rule p b x d y) 1
    let high y := highMark (availableRed rule p b x d y) (availableBlue rule p b x d y) 1
    decide (16 + x < otherTotal p x low ∨ otherTotal p x high < 16 + x)
  | .weight t =>
    let low y := lowMark (availableRed rule p b x d y) (availableBlue rule p b x d y) (y-t)
    let high y := highMark (availableRed rule p b x d y) (availableBlue rule p b x d y) (y-t)
    let lo := t * (16 + x) + otherTotal p x low
    let hi := t * (16 + x) + otherTotal p x high
    decide (d < rowBase p x - 2*hi ∨ rowBase p x - 2*lo < d)
  | .oddRed =>
    decide (x % 2 = 1 ∧
      otherTotal p x (fun y => if rowOddRedPossible rule p x y d (b y).2 then 1 else 0) ≤ 0)

theorem rowCutRejects_actual_false (rule : RowPairRule) (h : Avoiding A) (i : V) (b : RowBounds)
    (hb : ∀ j, (b (dev A j)).1 ≤ rowDeficit A j ∧ rowDeficit A j ≤ (b (dev A j)).2)
    (reason : RowCutReason) :
    rowCutRejects rule (profileOf A) b (dev A i) (rowDeficit A i) reason = false := by
  apply Bool.eq_false_iff.mpr
  intro hbad
  have hd : 16 + dev A i = deg A i := by unfold dev; ring
  have hrbase : rowBase (profileOf A) (dev A i) = 2 + devSum A - 2 * dev A i - (dev A i)^2 := by
    rw [rowBase, sum_profileOf h]
    rfl
  have hub (j : V) : rowDeficit A j ≤ (b (dev A j)).2 := (hb j).2
  cases reason with
  | initialWeight t =>
    have hm := neighbor_weight_range h i t
    dsimp only at hm
    simp only [rowCutRejects, decide_eq_true_eq, otherTotal, sum_profileOf h, hrbase, hd] at hbad
    have hi := dev_row_identity A i
    rcases hbad with hab | hab <;> linarith [hm.1, hm.2]
  | budget =>
    exact (not_lt_of_ge (row_state_budget h (fun y => (b y).1) (fun j => (hb j).1) i))
      (of_decide_eq_true hbad)
  | blocked =>
    exact (of_decide_eq_true hbad) (row_has_no_blocked_class rule h i (fun y => (b y).2) hub)
  | degree =>
    have hm := marked_row_bounds rule h i (fun y => (b y).2) hub (fun _ => 1)
    simp only [mul_one] at hm
    simp only [rowCutRejects, decide_eq_true_eq, hd] at hbad
    rcases hbad with hab | hab
    · exact (not_lt_of_ge hm.1) hab
    · exact (not_lt_of_ge hm.2) hab
  | weight t =>
    have hm := marked_row_bounds rule h i (fun y => (b y).2) hub (· - t)
    have hshift : (∑ j, A i j * (dev A j - t)) =
        (∑ j, A i j * dev A j) - t * deg A i := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, deg]
      ring
    dsimp only at hm
    rw [hshift] at hm
    simp only [rowCutRejects, decide_eq_true_eq, availableRed, availableBlue, hrbase, hd] at hbad
    have hi := dev_row_identity A i
    rcases hbad with hab | hab <;> linarith [hm.1, hm.2]
  | oddRed =>
    simp only [rowCutRejects, decide_eq_true_eq] at hbad
    exact (not_le_of_gt (row_has_odd_red_option rule h i (fun y => (b y).2) hub hbad.1)) hbad.2

def initialRowBounds (p : Profile) : RowBounds :=
  fun x => (x % 2, profileDeficitBudget p - profileOddCount p + x % 2)

theorem initialRowBounds_actual (h : Avoiding A) (i : V) :
    (initialRowBounds (profileOf A) (dev A i)).1 ≤ rowDeficit A i ∧
      rowDeficit A i ≤ (initialRowBounds (profileOf A) (dev A i)).2 := by
  refine ⟨vertex_parity_le_row_deficit h i, ?_⟩
  simp only [initialRowBounds, profileDeficitBudget_eq h, profileOddCount_eq h]
  exact row_deficit_le_budget_after_parity h i

private theorem rowDeficit_atMost70 (h : Avoiding A) (i : V) :
    rowDeficit A i ≤ 70 := by
  have hs : rowDeficit A i ≤ ∑ j, rowDeficit A j :=
    Finset.single_le_sum (fun j _ => row_deficit_nonnegative h j) (Finset.mem_univ i)
  have hn := Finset.sum_nonneg (s := Finset.univ)
    (fun j _ => deviationCost_nonnegative (dev A j))
  simp only [deviationCost, Finset.sum_sub_distrib, ← Finset.mul_sum] at hn
  change 0 ≤ 3 * variation A - devSum A at hn
  rw [global_deficit_sum h.symm] at hs
  omega

structure RowRestriction where
  degreeClass : ℤ
  lower : ℤ
  upper : ℤ
  witnesses : List (ℕ × RowCutReason)

def applyRestriction (b : RowBounds) (r : RowRestriction) : RowBounds :=
  fun x => if x = r.degreeClass then (r.lower,r.upper) else b x

def restrictionOK (rule : RowPairRule) (p : Profile) (b : RowBounds) (r : RowRestriction) : Bool :=
  let x := r.degreeClass
  (List.range 71).all fun n =>
    let d : ℤ := n
    decide (d < (b x).1 ∨ (b x).2 < d ∨ d % 2 ≠ x % 2 ∨ (r.lower ≤ d ∧ d ≤ r.upper)) ||
      r.witnesses.any fun w => w.1 == n && rowCutRejects rule p b x d w.2

theorem restriction_preserves (rule : RowPairRule) (h : Avoiding A) (b : RowBounds) (r : RowRestriction)
    (hb : ∀ j, (b (dev A j)).1 ≤ rowDeficit A j ∧ rowDeficit A j ≤ (b (dev A j)).2)
    (hr : restrictionOK rule (profileOf A) b r = true) :
    ∀ j, (applyRestriction b r (dev A j)).1 ≤ rowDeficit A j ∧
      rowDeficit A j ≤ (applyRestriction b r (dev A j)).2 := by
  intro i
  by_cases hx : dev A i = r.degreeClass
  · simp only [applyRestriction, hx, ite_true]
    have hnon := row_deficit_nonnegative h i
    have hupper := rowDeficit_atMost70 h i
    have hnat : ((rowDeficit A i).toNat : ℤ) = rowDeficit A i := Int.toNat_of_nonneg hnon
    have hmem : (rowDeficit A i).toNat ∈ List.range 71 := List.mem_range.mpr (by omega)
    have hcheck := List.all_eq_true.mp hr _ hmem
    change (decide _ || _) = true at hcheck
    rw [Bool.or_eq_true] at hcheck
    rcases hcheck with hpass | hcut
    · have hp := of_decide_eq_true hpass
      have hparity := row_deficit_mod_two h i
      have hbi := hb i
      rw [hnat, ← hx] at hp
      omega
    · obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hcut
      have hfalse := rowCutRejects_actual_false rule h i b hb w.2
      have hc := (Bool.and_eq_true_iff.mp hw).2
      rw [hnat, ← hx, hfalse] at hc
      contradiction
  · simpa only [applyRestriction, hx, ite_false] using hb i

def checkTrace (rule : RowPairRule) (p : Profile) : RowBounds → List RowRestriction → Bool
  | _, [] => true
  | b, r::rest => restrictionOK rule p b r && checkTrace rule p (applyRestriction b r) rest

def traceBounds (b : RowBounds) (rs : List RowRestriction) : RowBounds :=
  rs.foldl applyRestriction b

theorem trace_preserves (rule : RowPairRule) (h : Avoiding A) (b : RowBounds) (rs : List RowRestriction)
    (hb : ∀ j, (b (dev A j)).1 ≤ rowDeficit A j ∧ rowDeficit A j ≤ (b (dev A j)).2)
    (hc : checkTrace rule (profileOf A) b rs = true) :
    ∀ j, (traceBounds b rs (dev A j)).1 ≤ rowDeficit A j ∧
      rowDeficit A j ≤ (traceBounds b rs (dev A j)).2 := by
  induction rs generalizing b with
  | nil => exact hb
  | cons r rs ih =>
    obtain ⟨hr, htail⟩ := Bool.and_eq_true_iff.mp hc
    exact ih _ (restriction_preserves rule h b r hb hr) htail

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.rowColorPossible_actual
#print axioms LeapsInBounds.Proofs.BookRamsey611.row_has_odd_red_option
#print axioms LeapsInBounds.Proofs.BookRamsey611.marked_row_bounds
#print axioms LeapsInBounds.Proofs.BookRamsey611.trace_preserves
