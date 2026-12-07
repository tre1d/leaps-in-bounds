module

public import LeapsInBounds.Proofs.BookRamsey611.TrianglePairTripleChecks
public import LeapsInBounds.Proofs.BookRamsey611.TriangleVertexScore

@[expose] public section

/-!
# Budget, color, and odd red cuts for triangle vertex states

A round uses the minimum deficit in each class for the global budget and the
maximum for pair feasibility. The color and odd red tests use the neighbor
counts recorded in each state.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

variable {A : V → V → ℤ}

/-- Empty classes contribute zero. A class containing an actual state is nonempty. -/
def triangleStateDeficitBounds (states : List TriangleVertexState) : ℤ × ℤ :=
  let deficits := states.map TriangleVertexState.deficit
  (deficits.min?.getD 0, deficits.max?.getD 0)

theorem triangleStateDeficitBounds_of_mem {states : List TriangleVertexState}
    {s : TriangleVertexState} (hs : s ∈ states) :
    (triangleStateDeficitBounds states).1 ≤ s.deficit ∧
      s.deficit ≤ (triangleStateDeficitBounds states).2 := by
  let deficits := states.map TriangleVertexState.deficit
  have hm : s.deficit ∈ deficits := List.mem_map_of_mem hs
  have hne : deficits ≠ [] := by
    intro he
    simp [he] at hm
  obtain ⟨lo, hlo⟩ := Option.isSome_iff_exists.mp (List.isSome_min?_of_ne_nil hne)
  obtain ⟨hi, hhi⟩ := Option.isSome_iff_exists.mp (List.isSome_max?_of_ne_nil hne)
  change deficits.min?.getD 0 ≤ s.deficit ∧ s.deficit ≤ deficits.max?.getD 0
  rw [hlo, hhi]
  exact ⟨(List.le_min?_iff hlo).mp le_rfl _ hm, (List.max?_le_iff hhi).mp le_rfl _ hm⟩

private theorem triangleStateActualNeighborCount (h : Avoiding A) (i : V) (u : NeighborKind) :
    (((Finset.univ.erase i).filter (fun j => vertexNeighborKind A i j = u)).card : ℤ) =
      certificateNeighborCount (profileOf A) (dev A i) (actualTriangleVertexState A i) u := by
  obtain ⟨y, red⟩ := u
  cases red
  · rw [blue_neighbor_kind_count h i y]
    simp [certificateNeighborCount, triangleClassSize_profileOf h,
      triangleClassSize_actualTriangleVertexState h]
  · rw [red_neighbor_kind_count h i y]
    simp [certificateNeighborCount, triangleClassSize_actualTriangleVertexState h]

def triangleStateColorSupported (p : Profile) (upper : ℤ → ℤ) (x : ℤ)
    (s : TriangleVertexState) (y : ℤ) (red : Bool) : Bool :=
  decide (certificateNeighborCount p x s (y, red) ≤ 0) ||
    rowColorPossible highSumPairRule p x y s.deficit (upper y) red

private theorem triangleStateColorSupported_actual (h : Avoiding A) (upper : ℤ → ℤ)
    (hub : ∀ j, rowDeficit A j ≤ upper (dev A j)) (i : V) (y : ℤ) (red : Bool) :
    triangleStateColorSupported (profileOf A) upper (dev A i)
      (actualTriangleVertexState A i) y red = true := by
  simp only [triangleStateColorSupported, Bool.or_eq_true, decide_eq_true_eq]
  by_cases hn : certificateNeighborCount (profileOf A) (dev A i)
      (actualTriangleVertexState A i) (y, red) ≤ 0
  · exact Or.inl hn
  · apply Or.inr
    have hp := lt_of_not_ge hn
    rw [← triangleStateActualNeighborCount h] at hp
    have hcard : 0 < ((Finset.univ.erase i).filter
        (fun j => vertexNeighborKind A i j = (y, red))).card := by exact_mod_cast hp
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hcard
    obtain ⟨hj, hkind⟩ := Finset.mem_filter.mp hj
    have hne := (Finset.mem_erase.mp hj).1.symm
    change (dev A j, decide (A i j = 1)) = (y, red) at hkind
    obtain ⟨hy, hred⟩ := Prod.mk.inj hkind
    simpa only [actualTriangleVertexState, hy, hred] using
      rowColorPossible_actual highSumPairRule h hne (upper (dev A j)) (hub j)

def triangleStateCutKeeps (p : Profile) (types : List ℤ) (upper : ℤ → ℤ)
    (least totalMinimum budget x : ℤ) (s : TriangleVertexState) : Bool :=
  decide (s.deficit - least + totalMinimum ≤ budget) &&
    (types.all fun y => triangleStateColorSupported p upper x s y false &&
      triangleStateColorSupported p upper x s y true) &&
    (if x % 2 = 1 then
      types.any fun y => decide (0 < certificateNeighborCount p x s (y, true)) &&
        rowOddRedPossible highSumPairRule p x y s.deficit (upper y)
    else true)

private theorem triangleStateCutKeeps_actual (h : Avoiding A) (least upper : ℤ → ℤ)
    (hmin : ∀ j, least (dev A j) ≤ rowDeficit A j)
    (hub : ∀ j, rowDeficit A j ≤ upper (dev A j)) (i : V) :
    triangleStateCutKeeps (profileOf A) (certificatePopulatedDeviations (profileOf A)) upper
      (least (dev A i)) (profileTotal (profileOf A) least) (profileDeficitBudget (profileOf A))
      (dev A i) (actualTriangleVertexState A i) = true := by
  unfold triangleStateCutKeeps
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · exact decide_eq_true_iff.mpr (row_state_budget h least hmin i)
  · exact List.all_eq_true.mpr fun y _ => Bool.and_eq_true_iff.mpr
      ⟨triangleStateColorSupported_actual h upper hub i y false,
        triangleStateColorSupported_actual h upper hub i y true⟩
  · by_cases hi : dev A i % 2 = 1
    · rw [ite_eq_left hi]
      obtain ⟨j, hj, hodd⟩ := odd_deviation_has_odd_red_pair h i hi
      have hred : A i j = 1 := (Finset.mem_filter.mp hj).2
      have hne : i ≠ j := red_ne h hred
      apply List.any_eq_true.mpr
      refine ⟨dev A j, actual_deviation_populated h j, Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩⟩
      · apply decide_eq_true_iff.mpr
        rw [← triangleStateActualNeighborCount h]
        have hcard : 0 < ((Finset.univ.erase i).filter
            (fun k => vertexNeighborKind A i k = (dev A j, true))).card :=
          Finset.card_pos.mpr ⟨j, by simp [hne.symm, vertexNeighborKind, hred]⟩
        exact_mod_cast hcard
      · exact rowOddRedPossible_actual highSumPairRule h hne (upper (dev A j)) (hub j) hred hodd
    · rw [ite_eq_right hi]

private theorem triangleLookupMap {β : Type} (f : ℤ → β) {types : List ℤ} {x : ℤ}
    (hx : x ∈ types) : (types.map (fun y => (y, f y))).lookup x = some (f x) := by
  induction types with
  | nil => simp at hx
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst y
      simp
    · have htail : x ∈ ys := (List.mem_cons.mp hx).resolve_left hxy
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hxy, ih htail]

abbrev TriangleStateBins := List (ℤ × List TriangleVertexState)

def triangleStatesLookup (bins : TriangleStateBins) (x : ℤ) : List TriangleVertexState :=
  (bins.lookup x).getD []

def triangleStateBoundTable (types : List ℤ) (bins : TriangleStateBins) : ℤ → ℤ × ℤ :=
  let bounds := types.map fun y => (y, triangleStateDeficitBounds (triangleStatesLookup bins y))
  fun y => (bounds.lookup y).getD (0, 0)

private theorem triangleStateBoundTable_at {types : List ℤ} {x : ℤ} (hx : x ∈ types)
    (bins : TriangleStateBins) :
    triangleStateBoundTable types bins x = triangleStateDeficitBounds (triangleStatesLookup bins x) := by
  simp only [triangleStateBoundTable, triangleLookupMap _ hx, Option.getD_some]

/-- A supplementary state test using the current upper bound in each class. -/
abbrev TriangleStateExtraCut := (ℤ → ℤ) → ℤ → TriangleVertexState → Bool

/-- All rows in the next table use bounds computed from the same previous table. -/
def triangleStateCutRound (p : Profile) (types : List ℤ)
    (extra : TriangleStateExtraCut) (bins : TriangleStateBins) : TriangleStateBins :=
  let bounds := triangleStateBoundTable types bins
  let upper := fun y => (bounds y).2
  let totalMinimum := profileTotal p fun y => (bounds y).1
  let budget := profileDeficitBudget p
  types.map fun x =>
    let keeps := triangleStateCutKeeps p types upper (bounds x).1 totalMinimum budget x
    (x, (triangleStatesLookup bins x).filter fun s => keeps s && extra upper x s)

private theorem triangleStateCutRound_covers (h : Avoiding A) (extra : TriangleStateExtraCut)
    (hextra : ∀ upper, (∀ j, rowDeficit A j ≤ upper (dev A j)) →
      ∀ i, extra upper (dev A i) (actualTriangleVertexState A i) = true)
    {bins : TriangleStateBins}
    (hc : triangleStateTableCovers A (triangleStatesLookup bins)) :
    triangleStateTableCovers A (triangleStatesLookup
      (triangleStateCutRound (profileOf A) (certificatePopulatedDeviations (profileOf A)) extra bins)) := by
  let types := certificatePopulatedDeviations (profileOf A)
  let bounds := triangleStateBoundTable types bins
  let upper := fun y => (bounds y).2
  have hbounds (i : V) :
      (bounds (dev A i)).1 ≤ rowDeficit A i ∧ rowDeficit A i ≤ (bounds (dev A i)).2 := by
    dsimp only [bounds]
    rw [triangleStateBoundTable_at (actual_deviation_populated h i)]
    exact triangleStateDeficitBounds_of_mem (hc i)
  let keep := fun x s => triangleStateCutKeeps (profileOf A) types upper
    (bounds x).1 (profileTotal (profileOf A) (fun y => (bounds y).1))
    (profileDeficitBudget (profileOf A)) x s && extra upper x s
  have hkeep (i : V) : keep (dev A i) (actualTriangleVertexState A i) = true := by
    have hub (j : V) : rowDeficit A j ≤ upper (dev A j) := (hbounds j).2
    exact Bool.and_eq_true_iff.mpr
      ⟨triangleStateCutKeeps_actual h (fun y => (bounds y).1) upper (fun j => (hbounds j).1) hub i,
        hextra upper hub i⟩
  intro i
  change _ ∈ ((types.map fun x => (x, (triangleStatesLookup bins x).filter (keep x))).lookup
    (dev A i)).getD []
  rw [triangleLookupMap _ (actual_deviation_populated h i)]
  exact triangleStateTableCovers_filter hc keep hkeep i

def triangleStateCutRounds (p : Profile) (types : List ℤ) (extra : TriangleStateExtraCut) :
    ℕ → TriangleStateBins
  | 0 => types.map fun x => (x, triangleVertexStates p x)
  | n + 1 => triangleStateCutRound p types extra (triangleStateCutRounds p types extra n)

/-- Apply the basic cuts and a supplementary test in each round. -/
def prunedTriangleStateTableWith (p : Profile) (rounds : ℕ) (extra : TriangleStateExtraCut) :
    ℤ → List TriangleVertexState :=
  triangleStatesLookup (triangleStateCutRounds p (certificatePopulatedDeviations p) extra rounds)

/-- A sound supplementary test preserves coverage alongside the basic cuts. -/
theorem prunedTriangleStateTableWithCovers (h : Avoiding A) (rounds : ℕ)
    (extra : TriangleStateExtraCut)
    (hextra : ∀ upper, (∀ j, rowDeficit A j ≤ upper (dev A j)) →
      ∀ i, extra upper (dev A i) (actualTriangleVertexState A i) = true) :
    triangleStateTableCovers A (prunedTriangleStateTableWith (profileOf A) rounds extra) := by
  induction rounds with
  | zero =>
    intro i
    unfold prunedTriangleStateTableWith triangleStateCutRounds triangleStatesLookup
    rw [triangleLookupMap _ (actual_deviation_populated h i)]
    exact initialTriangleStateTableCovers h i
  | succ n ih =>
    exact triangleStateCutRound_covers h extra hextra
      (bins := triangleStateCutRounds (profileOf A) (certificatePopulatedDeviations (profileOf A)) extra n) ih

/-- Apply `rounds` of the budget, color, and odd red cuts to the initial table. -/
def prunedTriangleStateTable (p : Profile) (rounds : ℕ) : ℤ → List TriangleVertexState :=
  prunedTriangleStateTableWith p rounds (fun _ _ _ => true)

/-- Every state from an avoiding graph survives any number of basic rounds. -/
theorem prunedTriangleStateTableCovers (h : Avoiding A) (rounds : ℕ) :
    triangleStateTableCovers A (prunedTriangleStateTable (profileOf A) rounds) :=
  prunedTriangleStateTableWithCovers h rounds (fun _ _ _ => true) (fun _ _ _ => rfl)

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.prunedTriangleStateTableCovers
