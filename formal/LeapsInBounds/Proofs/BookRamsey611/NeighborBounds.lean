module

public import LeapsInBounds.Proofs.BookRamsey611.BookRamsey611

@[expose] public section

/-!
# Degree-profile bounds from the available neighbors

At a vertex of red degree `d`, the weighted red-neighbor sum is bounded by the
sum of the `d` smallest and the `d` largest available deviations. For a chosen
threshold, this follows by bounding each shifted contribution separately.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

private theorem sum_skip_self (i : V) (f : V → ℤ) :
    (∑ j, if j = i then 0 else f j) = (∑ j, f j) - f i := by
  have h : (∑ j, if j = i then 0 else f j) =
      ∑ j, (f j - if j = i then f i else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]
  rw [h, Finset.sum_sub_distrib]
  simp

theorem neighbor_weight_range (h : Avoiding A) (i : V) (t : ℤ) :
    let w := ∑ j, A i j * dev A j
    let low := ∑ j, min 0 (dev A j - t)
    let high := ∑ j, max 0 (dev A j - t)
    t * deg A i + low - min 0 (dev A i - t) ≤ w ∧
      w ≤ t * deg A i + high - max 0 (dev A i - t) := by
  dsimp only
  have hlow : ∀ j, (if j = i then 0 else min 0 (dev A j - t)) ≤
      A i j * (dev A j - t) := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [h.loopless]
    · rcases h.binary i j with ha | ha <;> simp [hj, ha]
  have hhigh : ∀ j, A i j * (dev A j - t) ≤
      (if j = i then 0 else max 0 (dev A j - t)) := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [h.loopless]
    · rcases h.binary i j with ha | ha <;> simp [hj, ha]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hlow j)
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hhigh j)
  have shift : (∑ j, A i j * (dev A j - t)) =
      (∑ j, A i j * dev A j) - t * deg A i := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, deg]
    ring
  rw [sum_skip_self, shift] at hl
  rw [sum_skip_self, shift] at hu
  constructor <;> linarith

/-- Every neighbor threshold gives necessary endpoint inequalities on the row deficit. -/
theorem neighbor_profile_window (h : Avoiding A) (i : V) (t : ℤ) :
    let x := dev A i
    let low := t * (16 + x) + (∑ j, min 0 (dev A j - t)) - min 0 (x - t)
    let high := t * (16 + x) + (∑ j, max 0 (dev A j - t)) - max 0 (x - t)
    let base := 2 + devSum A - 2 * x - x ^ 2
    x % 2 ≤ base - 2 * low ∧
      base - 2 * high ≤ 70 - 3 * variation A + devSum A -
        oddVertexCount A + x % 2 := by
  have hdeg : 16 + dev A i = deg A i := by unfold dev; ring
  dsimp only
  rw [hdeg]
  obtain ⟨hl, hu⟩ := neighbor_weight_range h i t
  have hb := row_deficit_le_budget_after_parity h i
  have hi := vertex_parity_le_row_deficit h i
  rw [dev_row_identity] at hb hi
  constructor <;> linarith

def neighborWindowOK (p : Profile) (x t : ℤ) : Bool :=
  let total := profileTotal p id
  let spare := profileDeficitBudget p - profileOddCount p
  let base := 2 + total - 2 * x - x ^ 2
  let lo := t * (16 + x) + profileTotal p (fun y => min 0 (y - t)) - min 0 (x - t)
  let hi := t * (16 + x) + profileTotal p (fun y => max 0 (y - t)) - max 0 (x - t)
  decide (x % 2 ≤ base - 2 * lo ∧ base - 2 * hi ≤ spare + x % 2)

/-- Reject a profile if any nonempty degree class violates a neighbor bound. -/
def passesNeighborBounds (p : Profile) : Bool :=
  p.all fun (x, n) => n == 0 || profileDeviations.all (neighborWindowOK p x)

theorem profileOf_passesNeighborBounds (h : Avoiding A) :
    passesNeighborBounds (profileOf A) = true := by
  simp only [passesNeighborBounds, List.all_eq_true]
  intro bin hn
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hn
  rw [Bool.or_eq_true]
  by_cases hz : deviationCount A y = 0
  · exact Or.inl (beq_iff_eq.mpr hz)
  · right
    rw [List.all_eq_true]
    intro s _
    have hpos : 0 < ((Finset.univ : Finset V).filter fun i => dev A i = y).card :=
      Nat.pos_of_ne_zero hz
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
    have hiy : dev A i = y := (Finset.mem_filter.mp hi).2
    have hc := neighbor_profile_window h i s
    dsimp only at hc
    rw [hiy] at hc
    simp only [neighborWindowOK, decide_eq_true_eq, sum_profileOf h]
    rw [profileDeficitBudget_eq h, profileOddCount_eq h]
    exact hc

def neighborProfiles : List Profile :=
  parityProfiles.filter passesNeighborBounds

def neighborRejectedProfiles : List Profile :=
  parityProfiles.filter (fun p => !(passesNeighborBounds p))

theorem profileOf_mem_neighborProfiles (h : Avoiding A) :
    profileOf A ∈ neighborProfiles := by
  exact List.mem_filter.mpr ⟨profileOf_mem_parityProfiles h, profileOf_passesNeighborBounds h⟩

theorem avoiding_graph_mem_neighborProfiles (G : SimpleGraph V)
    (hr : ¬ LeapsInBounds.BookRamsey.HasBook G 6)
    (hb : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11) :
    profileOf (graphMatrix G) ∈ neighborProfiles :=
  profileOf_mem_neighborProfiles (avoiding_graphMatrix G hr hb)

theorem profileOf_not_mem_neighborRejectedProfiles (h : Avoiding A) :
    profileOf A ∉ neighborRejectedProfiles := by
  intro hm
  have hfailed := (List.mem_filter.mp hm).2
  simp [profileOf_passesNeighborBounds h] at hfailed

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.neighbor_weight_range
#print axioms LeapsInBounds.Proofs.BookRamsey611.neighbor_profile_window
#print axioms LeapsInBounds.Proofs.BookRamsey611.avoiding_graph_mem_neighborProfiles
