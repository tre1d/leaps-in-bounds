module

public import LeapsInBounds.Proofs.BookRamsey611.StatePruning

@[expose] public section

/-!
# Initial vertex states for the triangle certificates

For each populated deviation class, choose the red counts in the nonzero
classes and use the remaining red degree for the zero class. The weighted
red count determines the row deficit. The parity and budget bounds are the
initial tests in the exact verifier's `local_states` routine.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

structure TriangleVertexState where
  deficit : ℤ
  redNeighbors : Profile
  deriving DecidableEq, Repr

/-- Read a class count from a degree profile or a red-neighbor profile. -/
def triangleClassSize (p : Profile) (x : ℤ) : ℕ :=
  (profileTotal p (fun y => if y = x then 1 else 0)).toNat

/-- The class size with the center vertex removed. -/
def triangleNeighborCapacity (p : Profile) (x y : ℤ) : ℕ :=
  triangleClassSize p y - (if x = y then 1 else 0)

/-- Choose counts in the given bins, leaving the remaining degree for the zero bin. -/
def fillRedNeighborProfiles (capacity : ℤ → ℕ) : List ℤ → ℕ → List Profile
  | [], degree => if degree ≤ capacity 0 then [[(0, degree)]] else []
  | y :: ys, degree =>
    (List.range (min (capacity y) degree + 1)).flatMap fun n =>
      (fillRedNeighborProfiles capacity ys (degree - n)).map ((y, n) :: ·)

private theorem mem_fillRedNeighborProfiles {capacity : ℤ → ℕ} {ys : List ℤ}
    {degree : ℕ} {r : Profile} :
    r ∈ fillRedNeighborProfiles capacity ys degree ↔
      r.map Prod.fst = ys ++ [0] ∧ (r.map Prod.snd).sum = degree ∧
      (∀ bin ∈ r, bin.2 ≤ capacity bin.1) := by
  induction ys generalizing degree r with
  | nil =>
    rcases r with _ | ⟨⟨y, n⟩, r⟩
    · by_cases h : degree ≤ capacity 0 <;> simp [fillRedNeighborProfiles, h]
    · rcases r with _ | ⟨bin, r⟩
      · by_cases h : degree ≤ capacity 0 <;> by_cases hy : y = 0 <;>
          by_cases hn : n = degree <;> simp_all [fillRedNeighborProfiles, Nat.not_le.mpr]
      · by_cases h : degree ≤ capacity 0 <;> simp [fillRedNeighborProfiles, h]
  | cons y ys ih =>
    constructor
    · intro hr
      rw [fillRedNeighborProfiles, List.mem_flatMap] at hr
      obtain ⟨n, hn, hr⟩ := hr
      obtain ⟨r, hrest, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hshape, hsum, hcap⟩ := ih.mp hrest
      obtain ⟨hc, hd⟩ : n ≤ capacity y ∧ n ≤ degree :=
        le_min_iff.mp (Nat.lt_succ_iff.mp (List.mem_range.mp hn))
      simp only [List.map_cons, List.cons_append, List.cons.injEq, true_and, List.sum_cons]
      refine ⟨hshape, by omega, ?_⟩
      intro bin hbin
      rcases List.mem_cons.mp hbin with rfl | hbin
      · exact hc
      · exact hcap bin hbin
    · rintro ⟨hshape, hsum, hcap⟩
      rcases r with _ | ⟨⟨z, n⟩, r⟩
      · simp at hshape
      · simp only [List.map_cons, List.cons_append, List.cons.injEq] at hshape
        obtain ⟨rfl, hshape⟩ := hshape
        change n + (r.map Prod.snd).sum = degree at hsum
        have hn : n ≤ min (capacity z) degree :=
          le_min (hcap (z, n) (List.mem_cons_self ..)) (by omega)
        rw [fillRedNeighborProfiles, List.mem_flatMap]
        refine ⟨n, List.mem_range.mpr (Nat.lt_succ_iff.mpr hn), List.mem_map.mpr ⟨r, ?_, rfl⟩⟩
        exact ih.mpr ⟨hshape, by omega, fun bin hbin => hcap bin (List.mem_cons_of_mem _ hbin)⟩

private theorem profileTotal_one (p : Profile) :
    profileTotal p (fun _ => 1) = ((p.map Prod.snd).sum : ℤ) := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    rcases b with ⟨y, n⟩
    simpa [profileTotal] using congrArg (fun s : ℤ => (n : ℤ) + s) ih

def triangleVertexDeficit (p : Profile) (x : ℤ) (r : Profile) : ℤ :=
  2 + profileTotal p id - 2 * x - x^2 - 2 * profileTotal r id

/-- The finite list of initial states for a center of deviation `x`. -/
def triangleVertexStates (p : Profile) (x : ℤ) : List TriangleVertexState :=
  let spare := profileDeficitBudget p - profileOddCount p
  if 0 < triangleClassSize p x ∧ 0 ≤ spare ∧ 0 ≤ 16 + x then
    (fillRedNeighborProfiles (triangleNeighborCapacity p x) nonzeroDeviations (16 + x).toNat)
      |>.filterMap fun r =>
        let d := triangleVertexDeficit p x r
        if x % 2 ≤ d ∧ d ≤ spare + x % 2 ∧ d % 2 = x % 2 then some ⟨d, r⟩ else none
  else []

/-- The computed table contains exactly the states satisfying the initial tests. -/
theorem mem_triangleVertexStates {p : Profile} {x : ℤ} {s : TriangleVertexState} :
    s ∈ triangleVertexStates p x ↔
      0 < triangleClassSize p x ∧ profileOddCount p ≤ profileDeficitBudget p ∧
      s.redNeighbors.map Prod.fst = profileDeviations ∧
      profileTotal s.redNeighbors (fun _ => 1) = 16 + x ∧
      (∀ bin ∈ s.redNeighbors, bin.2 ≤ triangleNeighborCapacity p x bin.1) ∧
      s.deficit = triangleVertexDeficit p x s.redNeighbors ∧
      x % 2 ≤ s.deficit ∧
      s.deficit ≤ profileDeficitBudget p - profileOddCount p + x % 2 ∧
      s.deficit % 2 = x % 2 := by
  by_cases hdegree : 0 ≤ 16 + x
  · simp only [triangleVertexStates, hdegree, sub_nonneg, and_true]
    split
    · rename_i hclass
      rw [List.mem_filterMap]
      simp only [mem_fillRedNeighborProfiles, profileDeviations, profileTotal_one]
      have hcast := Int.toNat_of_nonneg hdegree
      constructor
      · rintro ⟨r, ⟨hshape, hsum, hcap⟩, hr⟩
        split at hr
        · rename_i hd
          cases Option.some.inj hr
          exact ⟨hclass.1, hclass.2, hshape, hsum ▸ hcast, hcap, rfl, hd⟩
        · contradiction
      · rintro ⟨_, _, hshape, hsum, hcap, he, hd⟩
        refine ⟨s.redNeighbors, ⟨hshape, by omega, hcap⟩, ?_⟩
        rw [← he, ite_eq_left hd]
    · rename_i hclass
      simp only [List.not_mem_nil, false_iff]
      exact fun hs => hclass ⟨hs.1, hs.2.1⟩
  · simp only [triangleVertexStates, hdegree, and_false, ite_false, List.not_mem_nil, false_iff]
    intro hs
    have hn := hs.2.2.2.1
    rw [profileTotal_one] at hn
    omega

variable {A : V → V → ℤ}

theorem triangleClassSize_profileOf (h : Avoiding A) (x : ℤ) :
    triangleClassSize (profileOf A) x = deviationCount A x := by
  simp [triangleClassSize, sum_profileOf h, deviationCount]

theorem triangleClassSize_redNeighborProfile (h : Avoiding A) (i : V) (x : ℤ) :
    triangleClassSize (redNeighborProfile A i) x = redDeviationCount A i x := by
  simp only [triangleClassSize, sum_redNeighborProfile h, mul_ite, mul_one, mul_zero,
    ← Finset.sum_filter, redDeviationCount]
  rw [← Int.natCast_inj, Int.toNat_of_nonneg]
  · calc
      (∑ j with dev A j = x, A i j) = ∑ j with dev A j = x, if A i j = 1 then (1 : ℤ) else 0 :=
        Finset.sum_congr rfl fun j _ => (h.binary i j).elim (fun hj => by simp [hj])
          (fun hj => by simp [hj])
      _ = _ := by
        rw [← Finset.sum_filter]
        simp [neighbors, Finset.filter_filter, and_comm]
  · exact Finset.sum_nonneg fun j _ => (h.binary i j).elim (fun hj => by simp [hj])
      (fun hj => by simp [hj])

def actualTriangleVertexState (A : V → V → ℤ) (i : V) : TriangleVertexState :=
  ⟨rowDeficit A i, redNeighborProfile A i⟩

theorem triangleClassSize_actualTriangleVertexState (h : Avoiding A) (i : V) (x : ℤ) :
    triangleClassSize (actualTriangleVertexState A i).redNeighbors x = redDeviationCount A i x :=
  triangleClassSize_redNeighborProfile h i x

/-- Every vertex of an avoiding graph occurs in its initial state list. -/
theorem actualTriangleVertexState_mem (h : Avoiding A) (i : V) :
    actualTriangleVertexState A i ∈ triangleVertexStates (profileOf A) (dev A i) := by
  obtain ⟨hcap, hdegree, hdeficit⟩ := actual_red_neighbor_state h i
  apply mem_triangleVertexStates.mpr
  change _ ∧ _ ∧ (redNeighborProfile A i).map Prod.fst = _ ∧ _
  refine ⟨?_, ?_, ?_, hdegree, ?_, ?_, vertex_parity_le_row_deficit h i, ?_,
    row_deficit_mod_two h i⟩
  · rw [triangleClassSize_profileOf h]
    exact Finset.card_pos.mpr ⟨i, by simp⟩
  · rw [profileDeficitBudget_eq h, profileOddCount_eq h]
    exact odd_vertex_count_le_budget h
  · simp [redNeighborProfile, List.map_map, Function.comp_def]
  · intro bin hbin
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hbin
    exact Nat.le_sub_of_add_le (by
      simpa [triangleNeighborCapacity, triangleClassSize_profileOf h] using hcap y)
  · simpa only [actualTriangleVertexState, triangleVertexDeficit, sum_profileOf h, id_eq,
      devSum] using hdeficit
  · simpa only [actualTriangleVertexState, profileDeficitBudget_eq h, profileOddCount_eq h]
      using row_deficit_le_budget_after_parity h i

/-- Any test holding on all actual vertex states can filter the initial table. -/
theorem actualTriangleVertexState_mem_filter (h : Avoiding A) (i : V)
    (keep : TriangleVertexState → Bool) (hkeep : keep (actualTriangleVertexState A i) = true) :
    actualTriangleVertexState A i ∈ (triangleVertexStates (profileOf A) (dev A i)).filter keep :=
  List.mem_filter.mpr ⟨actualTriangleVertexState_mem h i, hkeep⟩

/-- The invariant for successive filters of a vertex-state table. -/
def triangleStateTableCovers (A : V → V → ℤ) (states : ℤ → List TriangleVertexState) : Prop :=
  ∀ i, actualTriangleVertexState A i ∈ states (dev A i)

theorem initialTriangleStateTableCovers (h : Avoiding A) :
    triangleStateTableCovers A (triangleVertexStates (profileOf A)) :=
  actualTriangleVertexState_mem h

theorem triangleStateTableCovers_filter {states : ℤ → List TriangleVertexState}
    (hc : triangleStateTableCovers A states) (keep : ℤ → TriangleVertexState → Bool)
    (hkeep : ∀ i, keep (dev A i) (actualTriangleVertexState A i) = true) :
    triangleStateTableCovers A (fun x => (states x).filter (keep x)) :=
  fun i => List.mem_filter.mpr ⟨hc i, hkeep i⟩

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.mem_triangleVertexStates
#print axioms LeapsInBounds.Proofs.BookRamsey611.actualTriangleVertexState_mem
