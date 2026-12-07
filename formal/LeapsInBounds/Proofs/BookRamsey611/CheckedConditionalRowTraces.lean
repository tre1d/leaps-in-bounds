module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedRedPageProfiles
public import LeapsInBounds.Proofs.BookRamsey611.ConditionalRowTraceBatch

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def checkedThroughConditionalRowTraces : List Profile :=
  checkedThroughConditionalColorTraces ++ conditionalRowTraceProfiles

theorem checkedThroughConditionalRowTraces_count : checkedThroughConditionalRowTraces.length = 756 := by
  rw [checkedThroughConditionalRowTraces, List.length_append, checkedThroughConditionalColorTraces_count,
    conditionalRowTraceProfiles_count]

theorem checkedThroughConditionalRowTraces_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughConditionalRowTraces) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughConditionalColorTraces_sound h hold
  · exact conditionalRowTraceProfiles_excluded h hnew

#print axioms checkedThroughConditionalRowTraces_sound

end LeapsInBounds.Proofs.BookRamsey611
