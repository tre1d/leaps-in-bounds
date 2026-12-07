module

public import LeapsInBounds.Proofs.BookRamsey611.TrianglePageTraceBatch
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch01
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch02
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch03
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch04
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch05
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch06
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch07
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch08
public import LeapsInBounds.Proofs.BookRamsey611.HighSumTraceBatch09

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatches : List (List ShortTraceCertificate) :=
  [highSumTraceBatch01, highSumTraceBatch02, highSumTraceBatch03,
    highSumTraceBatch04, highSumTraceBatch05, highSumTraceBatch06,
    highSumTraceBatch07, highSumTraceBatch08, highSumTraceBatch09]

theorem all_high_sum_traces_checked : highSumTraceBatches.flatten.all (shortTraceOKWith highSumPairRule) = true := by
  simp only [highSumTraceBatches, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    highSumTraceBatch01_checked, highSumTraceBatch02_checked, highSumTraceBatch03_checked,
    highSumTraceBatch04_checked, highSumTraceBatch05_checked, highSumTraceBatch06_checked,
    highSumTraceBatch07_checked, highSumTraceBatch08_checked, highSumTraceBatch09_checked, Bool.and_self]

def highSumTraceProfiles : List Profile :=
  highSumTraceBatches.flatten.map shortTraceProfile

theorem highSumTraceProfiles_count : highSumTraceProfiles.length = 66 := rfl

def checkedThroughHighSumTraces : List Profile :=
  checkedThroughTrianglePageTraces ++ highSumTraceProfiles

theorem checkedThroughHighSumTraces_count : checkedThroughHighSumTraces.length = 743 := by
  rw [checkedThroughHighSumTraces, List.length_append, checkedThroughTrianglePageTraces_count,
    highSumTraceProfiles_count]

theorem checkedThroughHighSumTraces_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughHighSumTraces) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughTrianglePageTraces_sound h hold
  · exact checked_trace_batch_sound_with h highSumPairRule _ all_high_sum_traces_checked hnew

#print axioms checkedThroughHighSumTraces_sound

end LeapsInBounds.Proofs.BookRamsey611
