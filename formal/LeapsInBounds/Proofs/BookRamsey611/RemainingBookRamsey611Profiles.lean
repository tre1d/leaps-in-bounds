module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedRangeTriangleCertificates
public import LeapsInBounds.Proofs.BookRamsey611.CheckedCleanTriangleCertificates
public import LeapsInBounds.Proofs.BookRamsey611.TwoLowVertices

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def regularRamsey611Profile : Profile :=
  profileDeviations.zip [0, 0, 0, 0, 0, 0, 0, 0, 0, 35]

def twoLowRamsey611Profile : Profile :=
  profileDeviations.zip [0, 0, 0, 2, 0, 0, 0, 0, 0, 33]

def remainingRamsey611Profiles : List Profile :=
  cleanTriangleCertificateProfiles ++ [regularRamsey611Profile, twoLowRamsey611Profile]

def histogramSortLE (p q : Profile) : Bool :=
  let key (histogram : Profile) := histogram.foldl (fun key bin => 36 * key + bin.2) 0
  decide (key p ≤ key q)

def mergeRamsey611Profiles : ℕ → List Profile → List Profile → List Profile
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, x :: xs, [] => x :: xs
  | n + 1, x :: xs, y :: ys =>
    if histogramSortLE x y then x :: mergeRamsey611Profiles n xs (y :: ys)
    else y :: mergeRamsey611Profiles n (x :: xs) ys

private theorem mergeRamsey611Profiles_perm (n : ℕ) (xs ys : List Profile) :
    (mergeRamsey611Profiles n xs ys).Perm (xs ++ ys) := by
  induction n generalizing xs ys with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    cases xs with
    | nil => simp [mergeRamsey611Profiles]
    | cons x xs =>
      cases ys with
      | nil => simp [mergeRamsey611Profiles]
      | cons y ys =>
        simp only [mergeRamsey611Profiles]
        split
        · exact (ih xs (y :: ys)).cons x
        · exact ((ih (x :: xs) ys).cons y).trans List.perm_middle.symm

/-- Bounded structural recursion lets the kernel check the partition directly. -/
def sortRamsey611Profiles : ℕ → List Profile → List Profile
  | 0, xs => xs
  | n + 1, xs =>
    if xs.length ≤ 1 then xs else
      let midpoint := xs.length / 2
      mergeRamsey611Profiles xs.length (sortRamsey611Profiles n (xs.take midpoint))
        (sortRamsey611Profiles n (xs.drop midpoint))

private theorem sortRamsey611Profiles_perm (n : ℕ) (xs : List Profile) :
    (sortRamsey611Profiles n xs).Perm xs := by
  induction n generalizing xs with
  | zero => exact List.Perm.refl _
  | succ n ih =>
    simp only [sortRamsey611Profiles]
    split
    · exact List.Perm.refl _
    · exact (mergeRamsey611Profiles_perm _ _ _).trans
        (((ih (xs.take _)).append (ih (xs.drop _))).trans (by rw [List.take_append_drop]))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem checked_ramsey611_profile_partition : sortRamsey611Profiles 10 parityProfiles =
    sortRamsey611Profiles 10 (checkedThroughRangeTriangleCertificates ++ remainingRamsey611Profiles) := by
  decide +kernel

theorem remainingRamsey611Profiles_count : remainingRamsey611Profiles.length = 11 := by
  rw [remainingRamsey611Profiles, List.length_append, cleanTriangleCertificateProfiles_count]
  rfl

/-- Every avoiding matrix has one of the clean-bound or analytic profiles. -/
theorem avoiding_profile_mem_ramsey611_remaining {A : V → V → ℤ} (h : Avoiding A) :
    profileOf A ∈ remainingRamsey611Profiles := by
  have hsorted := (sortRamsey611Profiles_perm 10 parityProfiles).mem_iff.mpr
    (profileOf_mem_parityProfiles h)
  rw [checked_ramsey611_profile_partition] at hsorted
  have hkeep := (sortRamsey611Profiles_perm 10
    (checkedThroughRangeTriangleCertificates ++ remainingRamsey611Profiles)).mem_iff.mp hsorted
  rcases List.mem_append.mp hkeep with hclosed | hremaining
  · exact ((checkedThroughRangeTriangleCertificates_sound h hclosed).2 rfl).elim
  · exact hremaining

def residualRamsey611Profiles : List Profile :=
  cleanTriangleCertificateProfiles ++ [regularRamsey611Profile]

theorem residualRamsey611Profiles_count : residualRamsey611Profiles.length = 10 := by
  rw [residualRamsey611Profiles, List.length_append, cleanTriangleCertificateProfiles_count]
  rfl

theorem avoiding_profile_mem_ramsey611_residual {A : V → V → ℤ} (h : Avoiding A) :
    profileOf A ∈ residualRamsey611Profiles := by
  have hp := avoiding_profile_mem_ramsey611_remaining h
  simp only [remainingRamsey611Profiles, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hp
  rcases hp with hclean | hregular | htwo
  · exact List.mem_append.mpr (Or.inl hclean)
  · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr hregular))
  · exact (twoLowProfile_excluded h (htwo.trans (by decide))).elim

theorem regular_deviation_of_profile {A : V → V → ℤ} (h : Avoiding A)
    (hp : profileOf A = regularRamsey611Profile) (i : V) : dev A i = 0 := by
  have hclasses := actual_deviation_populated h i
  rw [hp, show certificatePopulatedDeviations regularRamsey611Profile = [0] by decide] at hclasses
  exact List.mem_singleton.mp hclasses

#print axioms checked_ramsey611_profile_partition
#print axioms avoiding_profile_mem_ramsey611_remaining
#print axioms avoiding_profile_mem_ramsey611_residual

end LeapsInBounds.Proofs.BookRamsey611
