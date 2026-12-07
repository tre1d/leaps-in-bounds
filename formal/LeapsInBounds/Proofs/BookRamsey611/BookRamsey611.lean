module

public import LeapsInBounds.Statements.BookRamsey
public import Mathlib.Tactic

@[expose] public section

/-!
# Degree and deficit identities for `R(B₆,B₁₁) ≤ 35`

This adapts the adjacency-matrix counting and graph bridge from
`LeapsInBounds.Proofs.BookRamsey511` to the page caps of five and ten.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

abbrev V := Fin 35

def deg (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j, A i j

def common (A : V → V → ℤ) (i j : V) : ℤ :=
  ∑ k, A i k * A k j

def blueAdj (A : V → V → ℤ) (i j : V) : ℤ :=
  if i = j then 0 else 1 - A i j

def dev (A : V → V → ℤ) (i : V) : ℤ :=
  deg A i - 16

def devSum (A : V → V → ℤ) : ℤ :=
  ∑ i, dev A i

def variation (A : V → V → ℤ) : ℤ :=
  ∑ i, (dev A i) ^ 2

def deficit (A : V → V → ℤ) (i j : V) : ℤ :=
  deg A i + deg A j - 23 +
    A i j * (28 - deg A i - deg A j) - common A i j +
    (if i = j then 23 - deg A i else 0)

def rowDeficit (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j, deficit A i j

/-- A symmetric loopless binary matrix whose two colors satisfy the page caps. -/
structure Avoiding (A : V → V → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  loopless : ∀ i, A i i = 0
  binary : ∀ i j, A i j = 0 ∨ A i j = 1
  red_cap : ∀ i j, A i j = 1 → common A i j ≤ 5
  blue_cap : ∀ i j, i ≠ j → A i j = 0 → common (blueAdj A) i j ≤ 10

variable {A : V → V → ℤ}

theorem red_ne (h : Avoiding A) {i j : V} (hr : A i j = 1) : i ≠ j := by
  intro he
  subst j
  have hz := h.loopless i
  omega

theorem entry_nonnegative (h : Avoiding A) (i j : V) : 0 ≤ A i j := by
  rcases h.binary i j with hz | ho <;> omega

theorem common_symm (hs : ∀ i j, A i j = A j i) (i j : V) :
    common A i j = common A j i := by
  unfold common
  apply Finset.sum_congr rfl
  intro k _
  rw [hs i k, hs k j]
  ring

theorem deficit_symm (hs : ∀ i j, A i j = A j i) (i j : V) :
    deficit A i j = deficit A j i := by
  by_cases he : i = j
  · subst j
    rfl
  unfold deficit
  rw [ite_eq_right he, ite_eq_right (Ne.symm he), hs i j, common_symm hs i j]
  ring

theorem deficit_diag (h : Avoiding A) (i : V) : deficit A i i = 0 := by
  have hc : common A i i = deg A i := by
    unfold common deg
    apply Finset.sum_congr rfl
    intro k _
    rw [h.symm k i]
    rcases h.binary i k with hb | hb <;> simp [hb]
  unfold deficit
  rw [h.loopless i, hc, ite_eq_left rfl]
  ring

theorem red_common (h : Avoiding A) (i j : V) (hr : A i j = 1) :
    common A i j = 5 - deficit A i j := by
  unfold deficit
  rw [hr, ite_eq_right (red_ne h hr)]
  ring

theorem blue_pair_red_common (i j : V) (hne : i ≠ j) (hb : A i j = 0) :
    common A i j = 9 + dev A i + dev A j - deficit A i j := by
  unfold dev deficit
  rw [hb, ite_eq_right hne]
  ring

theorem blue_common_on_pair (h : Avoiding A) (i j : V) (hne : i ≠ j) :
    common (blueAdj A) i j = 33 - deg A i - deg A j + 2 * A i j + common A i j := by
  have hterm (k : V) : blueAdj A i k * blueAdj A k j =
      1 - A i k - A j k + A i k * A k j -
        (if k = i then 1 - A i j else 0) - (if k = j then 1 - A i j else 0) := by
    by_cases hi : k = i
    · subst k
      simp [blueAdj, hne, h.loopless, h.symm j i]
    · by_cases hj : k = j
      · subst k
        simp [blueAdj, hne, Ne.symm hne, h.loopless]
      · simp only [blueAdj, ite_eq_right (Ne.symm hi), ite_eq_right hj, ite_eq_right hi,
          h.symm k j]
        ring
  unfold common deg
  rw [show (∑ k, blueAdj A i k * blueAdj A k j) = _ from
    Finset.sum_congr rfl (fun k _ => hterm k)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  simp
  ring

theorem red_pair_blue_common (h : Avoiding A) (i j : V) (hr : A i j = 1) :
    common (blueAdj A) i j = 8 - dev A i - dev A j - deficit A i j := by
  rw [blue_common_on_pair h i j (red_ne h hr), hr, red_common h i j hr]
  unfold dev
  ring

theorem blue_common (h : Avoiding A) (i j : V) (hne : i ≠ j) (hb : A i j = 0) :
    common (blueAdj A) i j = 10 - deficit A i j := by
  rw [blue_common_on_pair h i j hne, hb, blue_pair_red_common i j hne hb]
  unfold dev
  ring

theorem deficit_nonnegative (h : Avoiding A) (i j : V) : 0 ≤ deficit A i j := by
  by_cases he : i = j
  · subst j
    simp [deficit_diag h]
  · rcases h.binary i j with hz | ho
    · have hcap := h.blue_cap i j he hz
      rw [blue_common h i j he hz] at hcap
      omega
    · have hcap := h.red_cap i j ho
      rw [red_common h i j ho] at hcap
      omega

theorem row_deficit_nonnegative (h : Avoiding A) (i : V) : 0 ≤ rowDeficit A i :=
  Finset.sum_nonneg (fun j _ => deficit_nonnegative h i j)

theorem clean_deficit_zero (h : Avoiding A) (i : V) (hc : rowDeficit A i = 0) (j : V) :
    deficit A i j = 0 := by
  have hle : deficit A i j ≤ rowDeficit A i :=
    Finset.single_le_sum (fun k _ => deficit_nonnegative h i k) (Finset.mem_univ j)
  exact le_antisymm (hc ▸ hle) (deficit_nonnegative h i j)

theorem common_row_sum (A : V → V → ℤ) (i : V) :
    (∑ j, common A i j) = ∑ k, A i k * deg A k := by
  unfold common deg
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem deficit_row_sum (A : V → V → ℤ) (i : V) :
    rowDeficit A i =
      62 * deg A i + (∑ j, deg A j) - 782 -
      (deg A i) ^ 2 - 2 * (∑ j, A i j * deg A j) := by
  have hs : (∑ j, A i j) = deg A i := rfl
  have hc := common_row_sum A i
  unfold rowDeficit deficit
  simp only [mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  rw [hs, hc]
  simp
  ring

theorem dev_sum_eq (A : V → V → ℤ) :
    devSum A = (∑ i, deg A i) - 560 := by
  unfold devSum dev
  rw [Finset.sum_sub_distrib]
  norm_num

theorem weighted_dev_sum (A : V → V → ℤ) (i : V) :
    (∑ j, A i j * dev A j) =
      (∑ j, A i j * deg A j) - 16 * deg A i := by
  unfold dev
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  change (∑ j, A i j * deg A j) - deg A i * 16 = _
  ring

theorem dev_row_identity (A : V → V → ℤ) (i : V) :
    rowDeficit A i = 2 + devSum A - 2 * dev A i - (dev A i) ^ 2 -
      2 * (∑ j, A i j * dev A j) := by
  rw [deficit_row_sum, dev_sum_eq, weighted_dev_sum]
  unfold dev
  ring

theorem sum_weighted_dev (hs : ∀ i j, A i j = A j i) :
    (∑ i, ∑ j, A i j * dev A j) = 16 * devSum A + variation A := by
  calc
    (∑ i, ∑ j, A i j * dev A j) = ∑ j, deg A j * dev A j := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_mul]
      congr 1
      unfold deg
      exact Finset.sum_congr rfl (fun i _ => hs i j)
    _ = ∑ j, (16 * dev A j + (dev A j) ^ 2) := by
      apply Finset.sum_congr rfl
      intro j _
      unfold dev
      ring
    _ = _ := by
      simp only [devSum, variation, Finset.sum_add_distrib, Finset.mul_sum]

/-- The total vertex deficit is the ordered-pair budget. -/
theorem global_deficit_sum (hs : ∀ i j, A i j = A j i) :
    (∑ i, rowDeficit A i) = 70 - 3 * variation A + devSum A := by
  rw [show (∑ i, rowDeficit A i) = _ from
    Finset.sum_congr rfl (fun i _ => dev_row_identity A i)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat]
  rw [sum_weighted_dev hs]
  change 35 * 2 + 35 * devSum A - 2 * devSum A - variation A -
    2 * (16 * devSum A + variation A) = _
  ring

/-- The profile enumerator charges `3 * x² - x` for each deviation `x`. -/
def deviationCost (x : ℤ) : ℤ := 3 * x ^ 2 - x

theorem deviationCost_nonnegative (x : ℤ) : 0 ≤ deviationCost x := by
  unfold deviationCost
  by_cases hx : x ≤ 0
  · linarith only [sq_nonneg x, hx]
  · have hfactor : 0 ≤ 3 * x - 1 := by omega
    nlinarith only [mul_nonneg (le_of_lt (lt_of_not_ge hx)) hfactor]

theorem deviation_budget (h : Avoiding A) : (∑ i, deviationCost (dev A i)) ≤ 70 := by
  have hsum : 0 ≤ ∑ i, rowDeficit A i :=
    Finset.sum_nonneg (fun i _ => row_deficit_nonnegative h i)
  rw [global_deficit_sum h.symm] at hsum
  unfold deviationCost
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change 3 * variation A - devSum A ≤ 70
  omega

theorem dev_range (h : Avoiding A) (i : V) : -4 ≤ dev A i ∧ dev A i ≤ 5 := by
  have hcost : deviationCost (dev A i) ≤ 70 :=
    (Finset.single_le_sum (fun j _ => deviationCost_nonnegative (dev A j))
      (Finset.mem_univ i)).trans (deviation_budget h)
  unfold deviationCost at hcost
  constructor
  · by_contra! hlow
    have hleft : 0 ≤ -dev A i - 5 := by omega
    have hright : 0 ≤ 16 - 3 * dev A i := by omega
    nlinarith only [hcost, mul_nonneg hleft hright]
  · by_contra! hhigh
    have hleft : 0 ≤ dev A i - 6 := by omega
    have hright : 0 ≤ 3 * dev A i + 17 := by omega
    nlinarith only [hcost, mul_nonneg hleft hright]

private theorem symmetric_sum_even (hs : ∀ i j, A i j = A j i)
    (hz : ∀ i, A i i = 0) (s : Finset V) :
    ∃ z : ℤ, (∑ i ∈ s, ∑ j ∈ s, A i j) = 2 * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z, hz'⟩ := ih
    have hcol : (∑ i ∈ s, A i a) = ∑ i ∈ s, A a i :=
      Finset.sum_congr rfl (fun i _ => hs i a)
    refine ⟨z + ∑ i ∈ s, A a i, ?_⟩
    simp only [Finset.sum_insert ha, hz a, zero_add, Finset.sum_add_distrib]
    rw [hcol, hz']
    ring

theorem degree_sum_even (h : Avoiding A) : ∃ z : ℤ, (∑ i, deg A i) = 2 * z :=
  symmetric_sum_even h.symm h.loopless Finset.univ

theorem dev_sum_even (h : Avoiding A) : devSum A % 2 = 0 := by
  obtain ⟨z, hz⟩ := degree_sum_even h
  rw [dev_sum_eq, hz]
  omega

def neighbors (C : V → V → ℤ) (i : V) : Finset V :=
  Finset.univ.filter (fun j => C i j = 1)

def redRowDeficit (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j ∈ neighbors A i, deficit A i j

def blueRowDeficit (A : V → V → ℤ) (i : V) : ℤ :=
  ∑ j ∈ neighbors (blueAdj A) i, deficit A i j

private theorem blueAdj_one_iff (i j : V) :
    blueAdj A i j = 1 ↔ i ≠ j ∧ A i j = 0 := by
  by_cases he : i = j <;> simp [blueAdj, he]

private theorem blueAdj_symm (h : Avoiding A) (i j : V) :
    blueAdj A i j = blueAdj A j i := by
  by_cases he : i = j
  · subst j
    rfl
  · simp [blueAdj, he, Ne.symm he, h.symm i j]

private theorem blueAdj_binary (h : Avoiding A) (i j : V) :
    blueAdj A i j = 0 ∨ blueAdj A i j = 1 := by
  by_cases he : i = j
  · simp [blueAdj, he]
  · rcases h.binary i j with hbit | hbit <;> simp [blueAdj, he, hbit]

private theorem neighbor_card_eq_deg {C : V → V → ℤ}
    (hbin : ∀ i j, C i j = 0 ∨ C i j = 1) (i : V) :
    ((neighbors C i).card : ℤ) = deg C i := by
  calc
    ((neighbors C i).card : ℤ) = ∑ j ∈ neighbors C i, (1 : ℤ) := by simp
    _ = ∑ j, C i j := by
      rw [neighbors, Finset.sum_filter]
      exact Finset.sum_congr rfl (fun j _ => by
        rcases hbin i j with hbit | hbit <;> simp [hbit])

/-- Every triangle in a color through `i` contributes two pages at `i`. -/
private theorem neighbor_page_sum_even {C : V → V → ℤ}
    (hs : ∀ i j, C i j = C j i) (hz : ∀ i, C i i = 0)
    (hbin : ∀ i j, C i j = 0 ∨ C i j = 1) (i : V) :
    ∃ z : ℤ, (∑ j ∈ neighbors C i, common C i j) = 2 * z := by
  have hcommon (j : V) : common C i j = ∑ k ∈ neighbors C i, C j k := by
    rw [common, neighbors, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro k _
    rcases hbin i k with hbit | hbit <;> simp [hbit, hs k j]
  simp only [hcommon]
  exact symmetric_sum_even hs hz (neighbors C i)

theorem red_row_deficit_mod_two (h : Avoiding A) (i : V) :
    redRowDeficit A i % 2 = dev A i % 2 := by
  obtain ⟨z, hz⟩ := neighbor_page_sum_even h.symm h.loopless h.binary i
  have hrow : redRowDeficit A i =
      ∑ j ∈ neighbors A i, (5 - common A i j) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hr := red_common h i j ((Finset.mem_filter.mp hj).2)
    omega
  rw [hrow, Finset.sum_sub_distrib, hz]
  simp [neighbor_card_eq_deg h.binary, dev]
  omega

theorem blue_row_deficit_mod_two (h : Avoiding A) (i : V) :
    blueRowDeficit A i % 2 = 0 := by
  obtain ⟨z, hz⟩ := neighbor_page_sum_even (blueAdj_symm h)
    (fun j => by simp [blueAdj]) (blueAdj_binary h) i
  have hrow : blueRowDeficit A i =
      ∑ j ∈ neighbors (blueAdj A) i, (10 - common (blueAdj A) i j) := by
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hne, hb⟩ := (blueAdj_one_iff i j).mp ((Finset.mem_filter.mp hj).2)
    have hcommon := blue_common h i j hne hb
    omega
  rw [hrow, Finset.sum_sub_distrib, hz]
  simp
  omega

theorem red_add_blue_row_deficit (h : Avoiding A) (i : V) :
    redRowDeficit A i + blueRowDeficit A i = rowDeficit A i := by
  unfold redRowDeficit blueRowDeficit rowDeficit neighbors
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : i = j
  · subst j
    simp [deficit_diag h]
  · rcases h.binary i j with hbit | hbit <;> simp [hbit, blueAdj_one_iff, he]

theorem row_deficit_mod_two (h : Avoiding A) (i : V) :
    rowDeficit A i % 2 = dev A i % 2 := by
  rw [← red_add_blue_row_deficit h i, Int.add_emod, red_row_deficit_mod_two h i,
    blue_row_deficit_mod_two h i]
  simp

def oddVertexCount (A : V → V → ℤ) : ℤ :=
  ((Finset.univ.filter (fun i => dev A i % 2 = 1)).card : ℤ)

theorem odd_vertex_count_eq_sum (A : V → V → ℤ) :
    oddVertexCount A = ∑ i, dev A i % 2 := by
  calc
    oddVertexCount A = ∑ i, if dev A i % 2 = 1 then (1 : ℤ) else 0 := by
      rw [← Finset.sum_filter]
      simp [oddVertexCount]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      split <;> omega

theorem vertex_parity_le_row_deficit (h : Avoiding A) (i : V) :
    dev A i % 2 ≤ rowDeficit A i := by
  have hparity := row_deficit_mod_two h i
  have hnonneg := row_deficit_nonnegative h i
  omega

/-- Each odd-deviation vertex spends at least one unit of the deficit budget. -/
theorem odd_vertex_count_le_budget (h : Avoiding A) :
    oddVertexCount A ≤ 70 - 3 * variation A + devSum A := by
  rw [odd_vertex_count_eq_sum, ← global_deficit_sum h.symm]
  exact Finset.sum_le_sum (fun i _ => vertex_parity_le_row_deficit h i)

theorem row_deficit_le_budget_after_parity (h : Avoiding A) (i : V) :
    rowDeficit A i ≤ 70 - 3 * variation A + devSum A - oddVertexCount A + dev A i % 2 := by
  have hle : rowDeficit A i - dev A i % 2 ≤ ∑ j, (rowDeficit A j - dev A j % 2) :=
    Finset.single_le_sum (fun j _ => sub_nonneg.mpr (vertex_parity_le_row_deficit h j))
      (Finset.mem_univ i)
  rw [Finset.sum_sub_distrib, global_deficit_sum h.symm, ← odd_vertex_count_eq_sum] at hle
  omega

/-! ## Enumeration of degree profiles -/

/-- A degree profile records the count in each deviation class. -/
abbrev Profile := List (ℤ × ℕ)

def nonzeroDeviations : List ℤ := [-4, -3, -2, -1, 1, 2, 3, 4, 5]

/-- Zero is last because its count is fixed once the other counts are chosen. -/
def profileDeviations : List ℤ := nonzeroDeviations ++ [0]

def deviationCount (A : V → V → ℤ) (x : ℤ) : ℕ :=
  (Finset.univ.filter (fun i => dev A i = x)).card

def profileOf (A : V → V → ℤ) : Profile :=
  profileDeviations.map (fun x => (x, deviationCount A x))

def profileTotal (p : Profile) (f : ℤ → ℤ) : ℤ :=
  (p.map (fun (x, n) => (n : ℤ) * f x)).sum

def profileDeficitBudget (p : Profile) : ℤ := 70 - profileTotal p deviationCost

def profileOddCount (p : Profile) : ℤ := profileTotal p (fun x => x % 2)

private theorem profileTotal_cost_nonnegative (p : Profile) : 0 ≤ profileTotal p deviationCost := by
  induction p with
  | nil => simp [profileTotal]
  | cons a p ih =>
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (deviationCost_nonnegative a.1)) ih

private theorem profileDeviations_nodup : profileDeviations.Nodup := by decide

private theorem dev_mem_profileDeviations (h : Avoiding A) (i : V) :
    dev A i ∈ profileDeviations.toFinset := by
  rcases dev_range h i with ⟨hl, hh⟩
  simp [profileDeviations, nonzeroDeviations]
  omega

/-- Summing by deviation classes agrees with summing over vertices. -/
theorem sum_profileOf (h : Avoiding A) (f : ℤ → ℤ) :
    profileTotal (profileOf A) f = ∑ i, f (dev A i) := by
  rw [profileTotal, profileOf, List.map_map, ← List.sum_toFinset _ profileDeviations_nodup]
  rw [← Finset.sum_fiberwise_of_maps_to' (s := (Finset.univ : Finset V))
    (t := profileDeviations.toFinset) (g := dev A) (fun i _ => dev_mem_profileDeviations h i) f]
  simp [Function.comp_def, deviationCount]

private theorem card_profileOf (h : Avoiding A) : ((profileOf A).map Prod.snd).sum = 35 := by
  rw [profileOf, List.map_map, ← List.sum_toFinset _ profileDeviations_nodup]
  exact (Finset.card_eq_sum_card_fiberwise (f := dev A) (s := Finset.univ)
    (t := profileDeviations.toFinset) (fun i _ => dev_mem_profileDeviations h i)).symm

theorem profileDeficitBudget_eq (h : Avoiding A) :
    profileDeficitBudget (profileOf A) = 70 - 3 * variation A + devSum A := by
  rw [profileDeficitBudget, sum_profileOf h]
  unfold deviationCost
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  change 70 - (3 * variation A - devSum A) = _
  ring

theorem profileOddCount_eq (h : Avoiding A) :
    profileOddCount (profileOf A) = oddVertexCount A := by
  rw [profileOddCount, sum_profileOf h, odd_vertex_count_eq_sum]

def profileMultiplicities (x : ℤ) (n : ℕ) (budget : ℤ) : List ℕ :=
  if 0 ≤ budget then
    let limit := if deviationCost x = 0 then n else min n (budget / deviationCost x).toNat
    List.range (limit + 1)
  else []

private theorem mem_profileMultiplicities {x : ℤ} {n k : ℕ} {budget : ℤ} :
    k ∈ profileMultiplicities x n budget ↔ k ≤ n ∧ (k : ℤ) * deviationCost x ≤ budget := by
  by_cases hb : 0 ≤ budget
  · by_cases hc : deviationCost x = 0
    · simp [profileMultiplicities, hb, hc]
    · have hpos : 0 < deviationCost x := lt_of_le_of_ne (deviationCost_nonnegative x) (Ne.symm hc)
      have hdiv : 0 ≤ budget / deviationCost x := Int.ediv_nonneg hb (le_of_lt hpos)
      simp only [profileMultiplicities, hb, hc, ite_true, ite_false, List.mem_range, Nat.lt_succ_iff,
        le_min_iff, ← Int.le_ediv_iff_mul_le hpos]
      omega
  · have hprod : 0 ≤ (k : ℤ) * deviationCost x :=
      mul_nonneg (Int.natCast_nonneg k) (deviationCost_nonnegative x)
    simp [profileMultiplicities, hb, show ¬ (k : ℤ) * deviationCost x ≤ budget by omega]

/-- Enumerate nonzero counts within the remaining budgets, then fill the zero class. -/
def fillProfiles : List ℤ → ℕ → ℤ → List Profile
  | [], n, budget => if 0 ≤ budget then [[(0, n)]] else []
  | x :: xs, n, budget =>
    (profileMultiplicities x n budget).flatMap
      (fun k => (fillProfiles xs (n - k) (budget - (k : ℤ) * deviationCost x)).map ((x, k) :: ·))

private theorem mem_fillProfiles {xs : List ℤ} {n : ℕ} {budget : ℤ} {p : Profile} :
    p ∈ fillProfiles xs n budget ↔
      p.map Prod.fst = xs ++ [0] ∧ (p.map Prod.snd).sum = n ∧
      profileTotal p deviationCost ≤ budget := by
  induction xs generalizing n budget p with
  | nil =>
    rcases p with _ | ⟨⟨x, k⟩, p⟩
    · by_cases hb : 0 ≤ budget <;> simp [fillProfiles, hb]
    · rcases p with _ | ⟨head, p⟩
      · by_cases hx : x = 0
        · subst x
          by_cases hb : 0 ≤ budget <;> simp [fillProfiles, hb, profileTotal, deviationCost]
        · by_cases hb : 0 ≤ budget <;> simp [fillProfiles, hb, hx]
      · by_cases hb : 0 ≤ budget <;> simp [fillProfiles, hb]
  | cons x xs ih =>
    constructor
    · intro hp
      rw [fillProfiles, List.mem_flatMap] at hp
      obtain ⟨k, hk, hp⟩ := hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hl, hn, hb⟩ := ih.mp hq
      have hkn := (mem_profileMultiplicities.mp hk).1
      simp only [List.map_cons, List.cons_append, List.cons.injEq, true_and, List.sum_cons]
      refine ⟨hl, by omega, ?_⟩
      change (k : ℤ) * deviationCost x + profileTotal q deviationCost ≤ budget
      omega
    · rintro ⟨hl, hn, hb⟩
      rcases p with _ | ⟨⟨y, k⟩, p⟩
      · simp at hl
      · simp only [List.map_cons, List.cons_append, List.cons.injEq] at hl
        obtain ⟨hy, hl⟩ := hl
        subst y
        change k + (p.map Prod.snd).sum = n at hn
        change (k : ℤ) * deviationCost x + profileTotal p deviationCost ≤ budget at hb
        rw [fillProfiles, List.mem_flatMap]
        refine ⟨k, mem_profileMultiplicities.mpr ⟨by omega, ?_⟩,
          List.mem_map.mpr ⟨p, ih.mpr ⟨hl, by omega, by omega⟩, rfl⟩⟩
        have hnonneg := profileTotal_cost_nonnegative p
        omega

private theorem fillProfiles_nodup (xs : List ℤ) (n : ℕ) (budget : ℤ) :
    (fillProfiles xs n budget).Nodup := by
  induction xs generalizing n budget with
  | nil => by_cases hb : 0 ≤ budget <;> simp [fillProfiles, hb]
  | cons x xs ih =>
    rw [fillProfiles, List.nodup_flatMap]
    refine ⟨fun k _ => (ih _ _).map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    have hchoices : (profileMultiplicities x n budget).Nodup := by
      unfold profileMultiplicities
      split
      · exact List.nodup_range
      · exact List.nodup_nil
    apply hchoices.imp
    intro k l hkl
    show List.Disjoint _ _
    intro p hpk hpl
    obtain ⟨pk, _, rfl⟩ := List.mem_map.mp hpk
    obtain ⟨pl, _, he⟩ := List.mem_map.mp hpl
    exact hkl (congrArg Prod.snd (List.cons.inj he).1).symm

def initialProfiles : List Profile :=
  (fillProfiles nonzeroDeviations 35 70).filter (fun p => decide (profileTotal p id % 2 = 0))

def parityProfiles : List Profile :=
  initialProfiles.filter (fun p => decide (profileOddCount p ≤ profileDeficitBudget p))

def parityRejectedProfiles : List Profile :=
  initialProfiles.filter (fun p => decide (profileDeficitBudget p < profileOddCount p))

/-- Exactly the profiles with 35 vertices, the deviation cost bound and even `X`. -/
theorem mem_initialProfiles (p : Profile) :
    p ∈ initialProfiles ↔
      p.map Prod.fst = profileDeviations ∧ (p.map Prod.snd).sum = 35 ∧
      profileTotal p deviationCost ≤ 70 ∧ profileTotal p id % 2 = 0 := by
  simp [initialProfiles, mem_fillProfiles, profileDeviations, and_assoc]

theorem initialProfiles_nodup : initialProfiles.Nodup :=
  (fillProfiles_nodup nonzeroDeviations 35 70).filter _

theorem profileOf_mem_initialProfiles (h : Avoiding A) : profileOf A ∈ initialProfiles := by
  apply (mem_initialProfiles _).mpr
  refine ⟨by simp [profileOf, List.map_map, Function.comp_def], card_profileOf h, ?_, ?_⟩
  · rw [sum_profileOf h]
    exact deviation_budget h
  · rw [sum_profileOf h]
    exact dev_sum_even h

theorem profileOf_mem_parityProfiles (h : Avoiding A) : profileOf A ∈ parityProfiles := by
  refine List.mem_filter.mpr ⟨profileOf_mem_initialProfiles h, decide_eq_true ?_⟩
  rw [profileOddCount_eq h, profileDeficitBudget_eq h]
  exact odd_vertex_count_le_budget h

/-- No graph avoiding the two books can realize a parity-rejected profile. -/
theorem profileOf_not_mem_parityRejectedProfiles (h : Avoiding A) :
    profileOf A ∉ parityRejectedProfiles := by
  intro hm
  have hf := of_decide_eq_true (List.mem_filter.mp hm).2
  change profileDeficitBudget (profileOf A) < profileOddCount (profileOf A) at hf
  rw [profileDeficitBudget_eq h, profileOddCount_eq h] at hf
  exact not_lt_of_ge (odd_vertex_count_le_budget h) hf

section

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem initial_profile_count : initialProfiles.length = 1568 := by decide +kernel

theorem parity_profile_count : parityProfiles.length = 865 := by decide +kernel

theorem parity_rejected_profile_count : parityRejectedProfiles.length = 703 := by decide +kernel

end

open LeapsInBounds.BookRamsey

/-- The integral adjacency matrix of a graph on the 35 vertices. -/
noncomputable def graphMatrix (G : SimpleGraph V) (i j : V) : ℤ := by
  classical
  exact if G.Adj i j then 1 else 0

@[simp] theorem graphMatrix_one_iff (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = 1 ↔ G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

@[simp] theorem graphMatrix_zero_iff (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = 0 ↔ ¬G.Adj i j := by
  classical
  by_cases ha : G.Adj i j <;> simp [graphMatrix, ha]

theorem graphMatrix_symm (G : SimpleGraph V) (i j : V) :
    graphMatrix G i j = graphMatrix G j i := by
  classical
  unfold graphMatrix
  by_cases ha : G.Adj i j
  · simp [ha, G.adj_symm ha]
  · have hnot : ¬ G.Adj j i := fun hh => ha (G.adj_symm hh)
    simp [ha, hnot]

theorem graphMatrix_compl (G : SimpleGraph V) :
    blueAdj (graphMatrix G) = graphMatrix Gᶜ := by
  classical
  funext i j
  by_cases he : i = j
  · subst j
    simp [blueAdj, graphMatrix]
  · by_cases ha : G.Adj i j <;> simp [blueAdj, graphMatrix, he, ha, SimpleGraph.compl_adj]

theorem hasBook_of_common_ge {m : ℕ} (G : SimpleGraph V) (i j : V) (ha : G.Adj i j)
    (hm : (m : ℤ) ≤ common (graphMatrix G) i j) : HasBook G m := by
  classical
  let pages := Finset.univ.filter (fun k : V => G.Adj i k ∧ G.Adj j k)
  have hcount : common (graphMatrix G) i j = (pages.card : ℤ) := by
    unfold common
    calc
      (∑ k : V, graphMatrix G i k * graphMatrix G k j) =
          ∑ k : V, if G.Adj i k ∧ G.Adj j k then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro k _
        have hs : G.Adj k j ↔ G.Adj j k := ⟨G.adj_symm, G.adj_symm⟩
        by_cases hi : G.Adj i k <;> by_cases hj : G.Adj j k <;>
          simp [graphMatrix, hi, hj, hs]
      _ = (pages.card : ℤ) := by
        rw [← Finset.sum_filter]
        simp [pages]
  rw [hcount] at hm
  obtain ⟨s, hs, hcard⟩ := Finset.exists_subset_card_eq (show m ≤ pages.card by exact_mod_cast hm)
  exact ⟨i, j, ha, s, hcard, fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩

/-- A graph avoiding the two books yields a matrix satisfying the page caps. -/
theorem avoiding_graphMatrix (G : SimpleGraph V) (hr : ¬ HasBook G 6)
    (hb : ¬ HasBook Gᶜ 11) : Avoiding (graphMatrix G) := by
  refine ⟨graphMatrix_symm G, ?_, ?_, ?_, ?_⟩
  · intro i
    simp
  · intro i j
    classical
    by_cases h : G.Adj i j <;> simp [graphMatrix, h]
  · intro i j he
    by_contra! hcount
    exact hr (hasBook_of_common_ge G i j ((graphMatrix_one_iff G i j).mp he) (by omega))
  · intro i j hne he
    by_contra! hcount
    rw [graphMatrix_compl] at hcount
    exact hb (hasBook_of_common_ge Gᶜ i j ⟨hne, (graphMatrix_zero_iff G i j).mp he⟩
      (by omega))

/-- The degree and deficit facts needed before enumerating avoiding profiles. -/
theorem avoiding_degree_profile (G : SimpleGraph V) (hr : ¬ HasBook G 6)
    (hb : ¬ HasBook Gᶜ 11) :
    let A := graphMatrix G
    (∑ i, rowDeficit A i) = 70 - 3 * variation A + devSum A ∧
      (∑ i, deviationCost (dev A i)) ≤ 70 ∧
      devSum A % 2 = 0 ∧
      (∀ i, -4 ≤ dev A i ∧ dev A i ≤ 5) := by
  let h := avoiding_graphMatrix G hr hb
  exact ⟨global_deficit_sum h.symm, deviation_budget h, dev_sum_even h, dev_range h⟩

theorem avoiding_profile_parity (G : SimpleGraph V) (hr : ¬ HasBook G 6)
    (hb : ¬ HasBook Gᶜ 11) :
    let A := graphMatrix G
    (∀ i, redRowDeficit A i % 2 = dev A i % 2 ∧ blueRowDeficit A i % 2 = 0) ∧
      oddVertexCount A ≤ 70 - 3 * variation A + devSum A := by
  let h := avoiding_graphMatrix G hr hb
  exact ⟨fun i => ⟨red_row_deficit_mod_two h i, blue_row_deficit_mod_two h i⟩,
    odd_vertex_count_le_budget h⟩

theorem avoiding_graph_profile_mem_parityProfiles (G : SimpleGraph V) (hr : ¬ HasBook G 6)
    (hb : ¬ HasBook Gᶜ 11) : profileOf (graphMatrix G) ∈ parityProfiles :=
  profileOf_mem_parityProfiles (avoiding_graphMatrix G hr hb)

theorem upperBound_of_no_avoiding (h : ∀ A : V → V → ℤ, ¬ Avoiding A) :
    UpperBound 6 11 35 := by
  classical
  intro G
  by_cases hr : HasBook G 6
  · exact Or.inl hr
  · right
    by_contra hb
    exact h (graphMatrix G) (avoiding_graphMatrix G hr hb)

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.dev_row_identity
#print axioms LeapsInBounds.Proofs.BookRamsey611.avoiding_degree_profile
#print axioms LeapsInBounds.Proofs.BookRamsey611.red_row_deficit_mod_two
#print axioms LeapsInBounds.Proofs.BookRamsey611.blue_row_deficit_mod_two
#print axioms LeapsInBounds.Proofs.BookRamsey611.avoiding_profile_parity
#print axioms LeapsInBounds.Proofs.BookRamsey611.avoiding_graph_profile_mem_parityProfiles
#print axioms LeapsInBounds.Proofs.BookRamsey611.initialProfiles_nodup
#print axioms LeapsInBounds.Proofs.BookRamsey611.initial_profile_count
#print axioms LeapsInBounds.Proofs.BookRamsey611.parity_profile_count
#print axioms LeapsInBounds.Proofs.BookRamsey611.parity_rejected_profile_count
