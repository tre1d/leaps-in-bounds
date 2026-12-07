module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedHighSumTraces
public import LeapsInBounds.Proofs.BookRamsey611.RedPageTail
public import LeapsInBounds.Proofs.BookRamsey611.ConditionalColorTraceBatch

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def redPageTailProfiles : List Profile :=
  [tenPositiveRedPageProfile, sixPositiveRedPageProfile, fivePositiveRedPageProfile]

theorem redPageTailProfiles_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ redPageTailProfiles) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  simp only [redPageTailProfiles, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ⟨conditionalCandidate_mem_parity (by decide), tenPositiveRedPageProfile_excluded h⟩
  · exact ⟨conditionalCandidate_mem_parity (by decide), sixPositiveRedPageProfile_excluded h⟩
  · exact ⟨conditionalCandidate_mem_parity (by decide), fivePositiveRedPageProfile_excluded h⟩

def checkedThroughRedPageProfiles : List Profile :=
  checkedThroughHighSumTraces ++ redPageTailProfiles

theorem checkedThroughRedPageProfiles_count : checkedThroughRedPageProfiles.length = 746 := by
  rw [checkedThroughRedPageProfiles, List.length_append, checkedThroughHighSumTraces_count]
  rfl

theorem checkedThroughRedPageProfiles_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughRedPageProfiles) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughHighSumTraces_sound h hold
  · exact redPageTailProfiles_sound h hnew

def checkedThroughConditionalColorTraces : List Profile :=
  checkedThroughRedPageProfiles ++ conditionalColorTraceProfiles

theorem checkedThroughConditionalColorTraces_count : checkedThroughConditionalColorTraces.length = 753 := by
  rw [checkedThroughConditionalColorTraces, List.length_append, checkedThroughRedPageProfiles_count,
    conditionalColorTraceProfiles_count]

theorem checkedThroughConditionalColorTraces_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughConditionalColorTraces) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughRedPageProfiles_sound h hold
  · exact conditionalColorTraceProfiles_excluded h hnew

#print axioms checkedThroughRedPageProfiles_sound
#print axioms checkedThroughConditionalColorTraces_sound

end LeapsInBounds.Proofs.BookRamsey611
