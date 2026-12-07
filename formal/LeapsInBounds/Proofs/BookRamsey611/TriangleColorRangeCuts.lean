module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleStateCuts

@[expose] public section

/-!
# Color deficit ranges for triangle vertex states

Each possible neighbor type bounds the deficit of every pair of that type.
Summing the bounds by color gives intervals for the red and blue row deficits.
Their sum must equal the row deficit, and the blue deficit must be even.
-/
namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def trianglePairDeficitOptions (p : Profile) (x y d u : ℤ) (red : Bool) : List ℤ :=
  ((List.range 11).map (fun n => (n : ℤ))).filter fun t =>
    pairDeficitFits x y d u red t && highSumPairRule.allows p x y d u red t

def trianglePairDeficitBounds (p : Profile) (x y d u : ℤ) (red : Bool) : ℤ × ℤ :=
  let options := trianglePairDeficitOptions p x y d u red
  (options.min?.getD 0, options.max?.getD 0)

private theorem trianglePairDeficitBounds_actual (h : Avoiding A) {i j : V} (hne : i ≠ j)
    (u : ℤ) (hu : rowDeficit A j ≤ u) :
    let bounds := trianglePairDeficitBounds (profileOf A) (dev A i) (dev A j)
      (rowDeficit A i) u (decide (A i j = 1))
    bounds.1 ≤ deficit A i j ∧ deficit A i j ≤ bounds.2 := by
  let red : Bool := decide (A i j = 1)
  let options := trianglePairDeficitOptions (profileOf A) (dev A i) (dev A j) (rowDeficit A i) u red
  have hfit : pairDeficitFits (dev A i) (dev A j) (rowDeficit A i) u red (deficit A i j) = true :=
    pairDeficitFits_actual h hne u hu
  have hparams := hfit
  simp only [pairDeficitFits, decide_eq_true_eq] at hparams
  have hcap := hparams.2.2.1
  have hten : deficit A i j ≤ 10 := by
    split at hcap
    · omega
    · exact hcap.trans (min_le_left _ _)
  have hnat := Int.toNat_of_nonneg (deficit_nonnegative h i j)
  have hsmall : (deficit A i j).toNat < 11 := by omega
  have hcast : deficit A i j ∈ (List.range 11).map (fun n => (n : ℤ)) := by
    rw [← hnat]
    exact List.mem_map_of_mem (f := fun n : ℕ => (n : ℤ)) (List.mem_range.mpr hsmall)
  have hmem : deficit A i j ∈ options := by
    exact List.mem_filter.mpr ⟨hcast, Bool.and_eq_true_iff.mpr
      ⟨hfit, highSumPairRule.sound h hne u hu⟩⟩
  have hneOptions : options ≠ [] := by
    intro he
    simp [he] at hmem
  obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_ne_nil hneOptions)
  obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_ne_nil hneOptions)
  change options.min?.getD 0 ≤ deficit A i j ∧ deficit A i j ≤ options.max?.getD 0
  rw [hlo, hhi]
  exact ⟨(List.le_min?_iff hlo).mp le_rfl _ hmem, (List.max?_le_iff hhi).mp le_rfl _ hmem⟩

def triangleColorDeficitBounds (p : Profile) (upper : ℤ → ℤ) (x : ℤ)
    (s : TriangleVertexState) (red : Bool) : ℤ × ℤ :=
  let weighted := (certificatePopulatedDeviations p).map fun y =>
    let count := certificateNeighborCount p x s (y, red)
    let bounds := trianglePairDeficitBounds p x y s.deficit (upper y) red
    (bounds.1 * count, bounds.2 * count)
  ((weighted.map Prod.fst).sum, (weighted.map Prod.snd).sum)

private theorem triangleColorDeficitBounds_actual (h : Avoiding A) (upper : ℤ → ℤ)
    (hub : ∀ j, rowDeficit A j ≤ upper (dev A j)) (i : V) (red : Bool) :
    let bounds := triangleColorDeficitBounds (profileOf A) upper (dev A i) (actualTriangleVertexState A i) red
    let total := if red then redRowDeficit A i else blueRowDeficit A i
    bounds.1 ≤ total ∧ total ≤ bounds.2 := by
  let others := (Finset.univ : Finset V).erase i
  let nearby := others.filter (fun j => (vertexNeighborKind A i j).2 = red)
  let types := certificatePopulatedDeviations (profileOf A)
  let count := fun y => certificateNeighborCount (profileOf A) (dev A i) (actualTriangleVertexState A i) (y, red)
  let bounds := fun y =>
    trianglePairDeficitBounds (profileOf A) (dev A i) y (rowDeficit A i) (upper y) red
  have hcount (y : ℤ) : (((nearby.filter (fun j => dev A j = y)).card : ℤ)) = count y := by
    have hfiber : nearby.filter (fun j => dev A j = y) =
        others.filter (fun j => vertexNeighborKind A i j = (y, red)) := by
      dsimp only [nearby]
      rw [Finset.filter_filter]
      ext j
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [vertexNeighborKind, Prod.mk.injEq]
      tauto
    rw [hfiber]
    dsimp only [others, count]
    cases red
    · rw [blue_neighbor_kind_count h i y]
      simp [certificateNeighborCount, triangleClassSize_profileOf h,
        triangleClassSize_actualTriangleVertexState h]
    · rw [red_neighbor_kind_count h i y]
      simp [certificateNeighborCount, triangleClassSize_actualTriangleVertexState h]
  have htypes : types.Nodup :=
    List.filter_sublist.nodup (show profileDeviations.Nodup by decide)
  have hcovered (j : V) (_ : j ∈ nearby) : dev A j ∈ types.toFinset :=
    List.mem_toFinset.mpr (actual_deviation_populated h j)
  have hweighted (f : ℤ → ℤ) :
      (∑ j ∈ nearby, f (dev A j)) = (types.map (fun y => f y * count y)).sum := by
    rw [neighbor_kind_charges_sum nearby types.toFinset (dev A) hcovered, ← List.sum_toFinset _ htypes]
    simp only [hcount]
  have hpair (j : V) (hj : j ∈ nearby) :
      (bounds (dev A j)).1 ≤ deficit A i j ∧ deficit A i j ≤ (bounds (dev A j)).2 := by
    obtain ⟨hm, hc⟩ := Finset.mem_filter.mp hj
    have hne := (Finset.mem_erase.mp hm).1.symm
    change (decide (A i j = 1) : Bool) = red at hc
    simpa only [bounds, hc] using trianglePairDeficitBounds_actual h hne (upper (dev A j)) (hub j)
  have htotal :
      (∑ j ∈ nearby, deficit A i j) = if red then redRowDeficit A i else blueRowDeficit A i := by
    have hnearby : nearby = neighbors (if red then A else blueAdj A) i := by
      ext j
      by_cases hji : j = i
      · subst j
        cases red <;> simp [nearby, others, neighbors, blueAdj, h.loopless]
      · have hij : i ≠ j := Ne.symm hji
        rcases h.binary i j with haj | haj <;> cases red <;>
          simp [nearby, others, neighbors, vertexNeighborKind, blueAdj, hji, hij, haj]
    rw [hnearby]
    cases red <;> rfl
  have hlo := Finset.sum_le_sum (fun j hj => (hpair j hj).1)
  have hhi := Finset.sum_le_sum (fun j hj => (hpair j hj).2)
  rw [htotal, hweighted (fun y => (bounds y).1)] at hlo
  rw [htotal, hweighted (fun y => (bounds y).2)] at hhi
  simp only [triangleColorDeficitBounds, List.map_map, Function.comp_def]
  exact ⟨hlo, hhi⟩

def triangleColorRangeCut (p : Profile) : TriangleStateExtraCut :=
  fun upper x s =>
    let blue := triangleColorDeficitBounds p upper x s false
    let red := triangleColorDeficitBounds p upper x s true
    let lo := max blue.1 (s.deficit - red.2)
    let hi := min blue.2 (s.deficit - red.1)
    decide (lo + lo % 2 ≤ hi)

private theorem triangleColorRangeCut_actual (h : Avoiding A) (upper : ℤ → ℤ)
    (hub : ∀ j, rowDeficit A j ≤ upper (dev A j)) (i : V) :
    triangleColorRangeCut (profileOf A) upper (dev A i) (actualTriangleVertexState A i) = true := by
  have hr := triangleColorDeficitBounds_actual h upper hub i true
  have hb := triangleColorDeficitBounds_actual h upper hub i false
  exact decide_eq_true_iff.mpr (blue_deficit_between_color_ranges h i hr.1 hr.2 hb.1 hb.2)

/-- Apply the basic state cuts and the color deficit range test in each round. -/
def rangePrunedTriangleStateTable (p : Profile) (rounds : ℕ) : ℤ → List TriangleVertexState :=
  prunedTriangleStateTableWith p rounds (triangleColorRangeCut p)

/-- Every state from an avoiding graph survives the color deficit range cuts. -/
theorem rangePrunedTriangleStateTableCovers (h : Avoiding A) (rounds : ℕ) :
    triangleStateTableCovers A (rangePrunedTriangleStateTable (profileOf A) rounds) :=
  prunedTriangleStateTableWithCovers h rounds (triangleColorRangeCut (profileOf A))
    (triangleColorRangeCut_actual h)

#print axioms rangePrunedTriangleStateTableCovers

end LeapsInBounds.Proofs.BookRamsey611
