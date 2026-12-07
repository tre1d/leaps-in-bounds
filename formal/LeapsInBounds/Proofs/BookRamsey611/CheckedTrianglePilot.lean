module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedConditionalRowTraces
public import LeapsInBounds.Proofs.BookRamsey611.TriangleProfilePilot
public import LeapsInBounds.Proofs.BookRamsey611.TriangleProfileGeometryPilot

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def trianglePilotProfiles : List Profile :=
  [twoNegTwoOneNegOneThreePositiveProfile, twoNegTwoFourPositiveProfile,
    twoNegOneFourPositiveProfile, zeroSixPositiveProfile]

theorem trianglePilotProfiles_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ trianglePilotProfiles) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  simp only [trianglePilotProfiles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨conditionalCandidate_mem_parity (by decide), twoNegTwoOneNegOneThreePositiveProfile_excluded h⟩
  · exact ⟨conditionalCandidate_mem_parity (by decide), twoNegTwoFourPositiveProfile_excluded h⟩
  · exact ⟨conditionalCandidate_mem_parity (by decide), twoNegOneFourPositiveProfile_excluded h⟩
  · exact ⟨conditionalCandidate_mem_parity (by decide), zeroSixPositiveProfile_excluded h⟩

def checkedThroughTrianglePilot : List Profile :=
  checkedThroughConditionalRowTraces ++ trianglePilotProfiles

theorem checkedThroughTrianglePilot_count : checkedThroughTrianglePilot.length = 760 := by
  rw [checkedThroughTrianglePilot, List.length_append, checkedThroughConditionalRowTraces_count]
  rfl

theorem checkedThroughTrianglePilot_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughTrianglePilot) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughConditionalRowTraces_sound h hold
  · exact trianglePilotProfiles_sound h hnew

#print axioms checkedThroughTrianglePilot_sound

end LeapsInBounds.Proofs.BookRamsey611
