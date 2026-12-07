module

public import LeapsInBounds.Proofs.BookRamsey611.StatePruning

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

theorem neighbor_kind_charges_sum {κ : Type} [DecidableEq κ]
    (s : Finset V) (types : Finset κ) (kind : V → κ)
    (covered : ∀ j ∈ s, kind j ∈ types) (weight : κ → ℤ) :
    (∑ j ∈ s, weight (kind j)) =
      ∑ u ∈ types, weight u * ((s.filter (fun j => kind j = u)).card : ℤ) := by
  rw [← Finset.sum_fiberwise_of_maps_to' (g := kind) covered weight]
  apply Finset.sum_congr rfl
  intro u _
  simp [mul_comm]

/-- The sum over ordered distinct outer vertices, grouped by the two neighbor types. -/
theorem ordered_wedge_charges_sum {κ : Type} [DecidableEq κ]
    (s : Finset V) (types : Finset κ) (kind : V → κ)
    (covered : ∀ j ∈ s, kind j ∈ types) (weight : κ → κ → ℤ) :
    let count := fun z => ((s.filter (fun j => kind j = z)).card : ℤ)
    (∑ j ∈ s, ∑ k ∈ s.erase j, weight (kind j) (kind k)) =
      ∑ u ∈ types, ∑ v ∈ types, weight u v * (count u * (count v - if u = v then 1 else 0)) := by
  let count := fun z => ((s.filter (fun j => kind j = z)).card : ℤ)
  have buckets (f : κ → ℤ) : (∑ j ∈ s, f (kind j)) = ∑ u ∈ types, f u * count u :=
    neighbor_kind_charges_sum s types kind covered f
  have split_diag (j : V) (hj : j ∈ s) :
      (∑ k ∈ s.erase j, weight (kind j) (kind k)) =
        (∑ k ∈ s, weight (kind j) (kind k)) - weight (kind j) (kind j) := by
    have hs := Finset.sum_erase_add s (fun k => weight (kind j) (kind k)) hj
    omega
  calc
    _ = (∑ j ∈ s, ∑ k ∈ s, weight (kind j) (kind k)) - ∑ j ∈ s, weight (kind j) (kind j) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl split_diag
    _ = (∑ u ∈ types, (∑ v ∈ types, weight u v * count v) * count u) -
        ∑ u ∈ types, weight u u * count u := by
      rw [buckets (fun u => ∑ k ∈ s, weight u (kind k)), buckets (fun u => weight u u)]
      simp only [buckets (weight _)]
    _ = _ := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro u hu
      have diagonal : weight u u * count u =
          ∑ v ∈ types, if u = v then weight u v * count u else 0 := by
        simp [hu]
      rw [diagonal, Finset.sum_mul, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro v _
      by_cases huv : u = v <;> simp only [huv, ite_true, ite_false] <;> ring

abbrev NeighborKind := ℤ × Bool

def vertexNeighborKind (A : V → V → ℤ) (i j : V) : NeighborKind :=
  (dev A j, decide (A i j = 1))

theorem red_neighbor_kind_count {A : V → V → ℤ} (h : Avoiding A) (i : V) (y : ℤ) :
    ((Finset.univ.erase i).filter (fun j => vertexNeighborKind A i j = (y, true))).card =
      redDeviationCount A i y := by
  unfold redDeviationCount neighbors
  congr 1
  ext j
  have hne : A i j = 1 → j ≠ i := fun hj => (red_ne h hj).symm
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and,
    vertexNeighborKind, Prod.mk.injEq, decide_eq_true_eq]
  exact ⟨fun hmem => ⟨hmem.2.2, hmem.2.1⟩, fun hmem => ⟨hne hmem.1, hmem.2, hmem.1⟩⟩

theorem blue_neighbor_kind_count {A : V → V → ℤ} (h : Avoiding A) (i : V) (y : ℤ) :
    (((Finset.univ.erase i).filter (fun j => vertexNeighborKind A i j = (y, false))).card : ℤ) =
      (deviationCount A y : ℤ) - (if dev A i = y then 1 else 0) - redDeviationCount A i y := by
  let all := (Finset.univ.erase i).filter (fun j => dev A j = y)
  let red := (Finset.univ.erase i).filter (fun j => vertexNeighborKind A i j = (y, true))
  let blue := (Finset.univ.erase i).filter (fun j => vertexNeighborKind A i j = (y, false))
  have hred : red = all.filter (fun j => (vertexNeighborKind A i j).2) := by
    ext j
    simp only [red, all, Finset.mem_filter, vertexNeighborKind, Prod.mk.injEq, decide_eq_true_eq]
    tauto
  have hblue : blue = all.filter (fun j => ¬ (vertexNeighborKind A i j).2) := by
    ext j
    simp only [blue, all, Finset.mem_filter, vertexNeighborKind, Prod.mk.injEq, Bool.not_eq_true]
    tauto
  have hpartition : red.card + blue.card = all.card := by
    rw [hred, hblue]
    exact Finset.card_filter_add_card_filter_not (s := all) _
  have hcard : (all.card : ℤ) = (deviationCount A y : ℤ) - (if dev A i = y then 1 else 0) := by
    unfold all deviationCount
    rw [Finset.filter_erase]
    by_cases hi : dev A i = y
    · have hmem : i ∈ (Finset.univ : Finset V).filter (fun j => dev A j = y) := by simp [hi]
      have he := Finset.card_erase_add_one hmem
      simp only [hi, ite_true]
      omega
    · rw [Finset.erase_eq_of_notMem (by simp [hi])]
      simp [hi]
  have hrc : red.card = redDeviationCount A i y := red_neighbor_kind_count h i y
  change (blue.card : ℤ) = _
  omega

#print axioms ordered_wedge_charges_sum
#print axioms blue_neighbor_kind_count

end LeapsInBounds.Proofs.BookRamsey611
