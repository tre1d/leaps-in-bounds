module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedShortTraces
public import LeapsInBounds.Proofs.BookRamsey611.OddRedTraceBatch

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem oddRedTraceProfiles_new {p : Profile} (hp : p ∈ oddRedTraceProfiles) :
    p ∉ checkedThroughShortTraces := by
  simp only [oddRedTraceProfiles, oddRedTraceBatch, List.map_cons, List.map_nil,
    List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> decide +kernel

def checkedThroughOddRedTraces : List Profile :=
  checkedThroughShortTraces ++ oddRedTraceProfiles

theorem checkedThroughOddRedTraces_count : checkedThroughOddRedTraces.length = 667 := by
  simp only [checkedThroughOddRedTraces, List.length_append, checkedThroughShortTraces_count,
    oddRedTraceProfiles, List.length_map, oddRedTraceBatch, List.length_cons, List.length_nil]

theorem checkedThroughOddRedTraces_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughOddRedTraces) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughShortTraces_sound h hold
  · exact oddRedTraceProfiles_excluded h hnew

#print axioms oddRedTraceProfiles_new
#print axioms checkedThroughOddRedTraces_sound

end LeapsInBounds.Proofs.BookRamsey611
