module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleChargeBalance
public import LeapsInBounds.Proofs.BookRamsey611.TriangleVertexStates
public import LeapsInBounds.Proofs.BookRamsey611.TriangleWedgeCharges

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

structure TriangleVertexWeights where
  base : ℤ → ℤ
  degree : ℤ → ℤ → NeighborKind → ℤ
  deficit : ℤ → ℤ → ℤ
  oddRed : ℤ → ℤ → ℤ
  wedge : ℤ → NeighborKind → NeighborKind → ℤ

def TriangleVertexWeights.endpoint (w : TriangleVertexWeights) (x d y : ℤ) (red : Bool) (t : ℤ) : ℤ :=
  w.degree x d (y, red) + w.deficit x d * t +
    w.oddRed x d * (if x % 2 = 1 ∧ red = true ∧ t % 2 = 1 then 1 else 0)

def certificateNeighborCount (p : Profile) (x : ℤ) (s : TriangleVertexState) (u : NeighborKind) : ℤ :=
  let redCount : ℤ := triangleClassSize s.redNeighbors u.1
  if u.2 then redCount else (triangleClassSize p u.1 : ℤ) - (if x = u.1 then 1 else 0) - redCount

def certificateVertexScore (p : Profile) (types : Finset NeighborKind)
    (w : TriangleVertexWeights) (x : ℤ) (s : TriangleVertexState) : ℤ :=
  let count := certificateNeighborCount p x s
  let d := s.deficit
  2 * (w.base x + w.deficit x d * d + w.oddRed x d * (if x % 2 = 1 then 1 else 0) +
    ∑ u ∈ types, w.degree x d u * count u) +
    ∑ u ∈ types, ∑ v ∈ types, w.wedge x u v * (count u * (count v - if u = v then 1 else 0))

variable {A : V → V → ℤ}

private theorem actual_neighbor_count (h : Avoiding A) (i : V) (u : NeighborKind) :
    (((Finset.univ.erase i).filter (fun j => vertexNeighborKind A i j = u)).card : ℤ) =
      certificateNeighborCount (profileOf A) (dev A i) (actualTriangleVertexState A i) u := by
  obtain ⟨y, red⟩ := u
  cases red
  · rw [blue_neighbor_kind_count h i y]
    simp [certificateNeighborCount, triangleClassSize_profileOf h,
      triangleClassSize_actualTriangleVertexState h]
  · rw [red_neighbor_kind_count h i y]
    simp [certificateNeighborCount, triangleClassSize_actualTriangleVertexState h]

private theorem charge_neighbors_eq_erase (i : V) :
    Finset.univ.filter (fun j => i ≠ j) = Finset.univ.erase i := by
  ext j
  simp [ne_comm]

private theorem charge_thirds_eq_erase (i j : V) :
    Finset.univ.filter (fun k => j ≠ k ∧ k ≠ i) = (Finset.univ.erase i).erase j := by
  ext k
  simp [ne_comm]

def oddRedIncidence (A : V → V → ℤ) (i j : V) : ℤ :=
  if dev A i % 2 = 1 ∧ A i j = 1 ∧ deficit A i j % 2 = 1 then 1 else 0

def oddRedCorrection (A : V → V → ℤ) (w : TriangleVertexWeights) (i : V) : ℤ :=
  w.oddRed (dev A i) (rowDeficit A i) *
    ((if dev A i % 2 = 1 then 1 else 0) - sumChargeNeighbors i (oddRedIncidence A i))

theorem oddRedCorrection_nonpos (h : Avoiding A) (w : TriangleVertexWeights) (i : V)
    (hnonneg : 0 ≤ w.oddRed (dev A i) (rowDeficit A i)) : oddRedCorrection A w i ≤ 0 := by
  unfold oddRedCorrection
  apply mul_nonpos_of_nonneg_of_nonpos hnonneg
  apply sub_nonpos.mpr
  rw [sumChargeNeighbors, charge_neighbors_eq_erase]
  by_cases hodd : dev A i % 2 = 1
  · obtain ⟨j, hj, ht⟩ := odd_deviation_has_odd_red_pair h i hodd
    have hr : A i j = 1 := (Finset.mem_filter.mp hj).2
    have hmem : j ∈ (Finset.univ : Finset V).erase i :=
      Finset.mem_erase.mpr ⟨(red_ne h hr).symm, Finset.mem_univ _⟩
    have hs := Finset.single_le_sum (f := oddRedIncidence A i)
      (fun j _ => by unfold oddRedIncidence; split <;> decide) hmem
    simpa [oddRedIncidence, hodd, hr, ht] using hs
  · simp [oddRedIncidence, hodd]

theorem certificateVertexScore_actual (h : Avoiding A) (types : Finset NeighborKind)
    (w : TriangleVertexWeights) (i : V)
    (covered : ∀ j ∈ (Finset.univ : Finset V).erase i, vertexNeighborKind A i j ∈ types) :
    certificateVertexScore (profileOf A) types w (dev A i) (actualTriangleVertexState A i) =
      vertexChargeScore (fun j => w.base (dev A j)) (oddRedCorrection A w)
        (fun a b => w.endpoint (dev A a) (rowDeficit A a) (dev A b) (decide (A a b = 1)) (deficit A a b))
        (fun a b c => w.wedge (dev A a) (vertexNeighborKind A a b) (vertexNeighborKind A a c)) i := by
  let s := (Finset.univ : Finset V).erase i
  let x := dev A i
  let d := rowDeficit A i
  let kind := vertexNeighborKind A i
  let count := certificateNeighborCount (profileOf A) x (actualTriangleVertexState A i)
  have hcount (u : NeighborKind) : (((s.filter (fun j => kind j = u)).card : ℤ)) = count u :=
    actual_neighbor_count h i u
  have hdegree := neighbor_kind_charges_sum s types kind covered (w.degree x d)
  have hwedge := ordered_wedge_charges_sum s types kind covered (w.wedge x)
  simp only [hcount] at hdegree hwedge
  have hd : (∑ j ∈ s, deficit A i j) = d := by
    simp [s, d, rowDeficit, deficit_diag h]
  have hend (j : V) :
      w.endpoint x d (dev A j) (decide (A i j = 1)) (deficit A i j) =
        w.degree x d (kind j) + w.deficit x d * deficit A i j + w.oddRed x d * oddRedIncidence A i j := by
    simp [TriangleVertexWeights.endpoint, kind, vertexNeighborKind, x, oddRedIncidence]
  have htotal : (∑ j ∈ s, w.endpoint x d (dev A j) (decide (A i j = 1)) (deficit A i j)) =
      (∑ u ∈ types, w.degree x d u * count u) + w.deficit x d * d +
        w.oddRed x d * ∑ j ∈ s, oddRedIncidence A i j := by
    simp only [hend, Finset.sum_add_distrib, ← Finset.mul_sum, hd, hdegree]
  unfold vertexChargeScore oddRedCorrection sumChargeNeighbors sumChargeThirds
  simp only [charge_neighbors_eq_erase, charge_thirds_eq_erase]
  change _ = 2 * w.base x + 2 * (w.oddRed x d * ((if x % 2 = 1 then 1 else 0) - ∑ j ∈ s, oddRedIncidence A i j)) +
    2 * (∑ j ∈ s, w.endpoint x d (dev A j) (decide (A i j = 1)) (deficit A i j)) +
    ∑ j ∈ s, ∑ k ∈ s.erase j, w.wedge x (kind j) (kind k)
  rw [htotal, hwedge]
  change 2 * (w.base x + w.deficit x d * d + w.oddRed x d * (if x % 2 = 1 then 1 else 0) +
    ∑ u ∈ types, w.degree x d u * count u) + _ = _
  ring

#print axioms oddRedCorrection_nonpos
#print axioms certificateVertexScore_actual

end LeapsInBounds.Proofs.BookRamsey611
