module

public import LeapsInBounds.Proofs.BookRamsey611.StatePruning
public import LeapsInBounds.Proofs.BookRamsey611.CongruencePruning

@[expose] public section

/-!
# A two-class state-pruning pilot

The profile has thirty zero deviations and five deviations equal to two.
The red-pair inequality forces every vertex to have at most one red
neighbor of deviation two. Summing from the other endpoints gives 90.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def zeroTwoProfile : Profile :=
  profileDeviations.map fun x => (x, if x = 0 then 30 else if x = 2 then 5 else 0)

private theorem red_count_as_sum (h : Avoiding A) (i : V) (x : ℤ) :
    (redDeviationCount A i x : ℤ) =
      ∑ j ∈ (Finset.univ : Finset V).filter (fun j => dev A j = x), A i j := by
  calc
    (redDeviationCount A i x : ℤ) = ∑ j ∈ (neighbors A i).filter (fun j => dev A j = x), (1 : ℤ) := by
      simp [redDeviationCount]
    _ = _ := by
      rw [neighbors, Finset.filter_filter, Finset.sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases hx : dev A j = x
      · rcases h.binary i j with ha | ha <;> simp [hx, ha]
      · simp [hx]

theorem zeroTwoProfile_excluded (h : Avoiding A) :
    profileOf A ≠ zeroTwoProfile := by
  intro hp
  have hmask : zeroTwoProfile.all (fun e => decide (e.2 = 0 ∨ e.1 = 0 ∨ e.1 = 2)) = true := by
    decide
  have hentry (x : ℤ) (hx : x ∈ profileDeviations) :
      (x, deviationCount A x) ∈ zeroTwoProfile := by
    rw [← hp]
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  have hclasses (i : V) : dev A i = 0 ∨ dev A i = 2 := by
    have hmem : dev A i ∈ profileDeviations := by
      obtain ⟨hl, hh⟩ := dev_range h i
      simp [profileDeviations, nonzeroDeviations]
      omega
    have hpos : 0 < deviationCount A (dev A i) := Finset.card_pos.mpr ⟨i, by simp⟩
    rcases of_decide_eq_true (List.all_eq_true.mp hmask _ (hentry _ hmem)) with hz | he
    · exact False.elim (Nat.ne_of_gt hpos hz)
    · exact he
  have hsize : deviationCount A 2 = 5 := by
    have htab : zeroTwoProfile.all (fun e => decide (e.1 ≠ 2 ∨ e.2 = 5)) = true := by decide
    have hcase := of_decide_eq_true (List.all_eq_true.mp htab _ (hentry 2 (by decide)))
    simpa using hcase
  have hX : devSum A = 10 := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    decide
  let c (i : V) : ℤ := redDeviationCount A i 2
  have hw (i : V) : (∑ j, A i j * dev A j) = 2 * c i := by
    rw [show c i = ∑ j ∈ (Finset.univ : Finset V).filter (fun j => dev A j = 2), A i j
      from red_count_as_sum h i 2, Finset.mul_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    rcases hclasses j with hj | hj
    · norm_num [hj]
    · simp [hj, mul_comm]
  have hrow (i : V) :
      rowDeficit A i = 12 - 2 * dev A i - (dev A i)^2 - 4 * c i := by
    rw [dev_row_identity, hX, hw]
    ring
  have hlocal (i : V) : c i ≤ 1 := by
    have hn := row_deficit_nonnegative h i
    have hri := hrow i
    rcases hclasses i with hi | hi
    · by_cases hc : 0 < redDeviationCount A i 2
      · obtain ⟨j, hj⟩ := Finset.card_pos.mp hc
        have hred : A i j = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
        have hdev : dev A j = 2 := (Finset.mem_filter.mp hj).2
        have hne := red_ne h hred
        have hbound := pair_deficit_bound h hne
        have hsign := neg_le_abs ((dev A i - dev A j) *
          (1 - (3 + dev A i + dev A j) * signMatrix A i j + 2 * deficit A i j))
        have ht := deficit_nonnegative h i j
        have hrj := hrow j
        have hcj : 0 ≤ c j := Int.natCast_nonneg _
        norm_num [hi, hdev, signMatrix_offdiag A hne, hred] at hbound hsign
        norm_num [hi] at hri
        norm_num [hdev] at hrj
        linarith
      · have hz : redDeviationCount A i 2 = 0 := by omega
        simp [c, hz]
    · norm_num [hi] at hri
      linarith
  have htotal : (∑ i, c i) = 90 := by
    let high := (Finset.univ : Finset V).filter (fun j => dev A j = 2)
    calc
      (∑ i, c i) = ∑ i, ∑ j ∈ high, A i j :=
        Finset.sum_congr rfl (fun i _ => red_count_as_sum h i 2)
      _ = ∑ j ∈ high, deg A j := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro j _
        exact Finset.sum_congr rfl (fun i _ => h.symm i j)
      _ = ∑ _j ∈ high, (18 : ℤ) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hd := (Finset.mem_filter.mp hj).2
        unfold dev at hd
        omega
      _ = 90 := by
        have hc : high.card = 5 := hsize
        simp [hc]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hlocal i)
  rw [htotal] at hl
  norm_num at hl

theorem zeroTwoProfile_in_parity : zeroTwoProfile ∈ parityProfiles :=
  conditionalCandidate_mem_parity (by decide)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem zeroTwoProfile_is_new : zeroTwoProfile ∉ certifiedProfileExclusions := by
  decide +kernel

def checkedExclusions : List Profile := zeroTwoProfile :: certifiedProfileExclusions

theorem checkedExclusions_count : checkedExclusions.length = 530 := by
  simp only [checkedExclusions, List.length_cons, certifiedProfileExclusions_count]

theorem checkedExclusions_nodup : checkedExclusions.Nodup :=
  List.nodup_cons.mpr ⟨zeroTwoProfile_is_new, certifiedProfileExclusions_nodup⟩

theorem checkedExclusions_sound (h : Avoiding A) {p : Profile}
    (hp : p ∈ checkedExclusions) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_cons.mp hp with he | hold
  · subst p
    exact ⟨zeroTwoProfile_in_parity, zeroTwoProfile_excluded h⟩
  · exact certifiedProfileExclusions_sound h hold

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.zeroTwoProfile_excluded
#print axioms LeapsInBounds.Proofs.BookRamsey611.zeroTwoProfile_is_new
#print axioms LeapsInBounds.Proofs.BookRamsey611.checkedExclusions_sound
