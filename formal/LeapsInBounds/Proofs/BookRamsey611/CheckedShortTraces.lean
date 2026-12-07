module

public import LeapsInBounds.Proofs.BookRamsey611.ZeroOneProfile
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch01
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch02
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch03
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch04
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch05
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch06
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch07
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch08
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch09
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch10
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch11
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch12
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch13
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch14
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch15
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch16
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceBatch17

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def shortTraceBatches : List (List ShortTraceCertificate) :=
  [shortTraceBatch01, shortTraceBatch02, shortTraceBatch03, shortTraceBatch04,
    shortTraceBatch05, shortTraceBatch06, shortTraceBatch07, shortTraceBatch08,
    shortTraceBatch09, shortTraceBatch10, shortTraceBatch11, shortTraceBatch12,
    shortTraceBatch13, shortTraceBatch14, shortTraceBatch15, shortTraceBatch16, shortTraceBatch17]

def shortTraceProfiles : List Profile :=
  shortTraceBatches.flatten.map shortTraceProfile

theorem all_short_traces_checked : shortTraceBatches.flatten.all shortTraceOK = true := by
  simp only [shortTraceBatches, List.flatten_cons, List.flatten_nil, List.all_append, List.all_nil,
    shortTraceBatch01_checked, shortTraceBatch02_checked, shortTraceBatch03_checked,
    shortTraceBatch04_checked, shortTraceBatch05_checked, shortTraceBatch06_checked,
    shortTraceBatch07_checked, shortTraceBatch08_checked, shortTraceBatch09_checked,
    shortTraceBatch10_checked, shortTraceBatch11_checked, shortTraceBatch12_checked,
    shortTraceBatch13_checked, shortTraceBatch14_checked, shortTraceBatch15_checked,
    shortTraceBatch16_checked, shortTraceBatch17_checked, Bool.and_self]

set_option maxRecDepth 20000 in
theorem shortTraceProfiles_count : shortTraceProfiles.length = 134 := by
  decide +kernel

theorem shortTraceProfiles_excluded {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ shortTraceProfiles) :
    p ∈ parityProfiles ∧ profileOf A ≠ p :=
  checked_trace_batch_sound h _ all_short_traces_checked hp

def checkedThroughShortTraces : List Profile :=
  zeroOneProfile :: (checkedExclusions ++ shortTraceProfiles)

theorem checkedThroughShortTraces_count : checkedThroughShortTraces.length = 665 := by
  simp only [checkedThroughShortTraces, List.length_cons, List.length_append, checkedExclusions_count,
    shortTraceProfiles_count]

theorem checkedThroughShortTraces_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughShortTraces) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_cons.mp hp with he | hold
  · subst p
    exact ⟨zeroOneProfile_in_parity, zeroOneProfile_excluded h⟩
  · rcases List.mem_append.mp hold with hex | htrace
    · exact checkedExclusions_sound h hex
    · exact shortTraceProfiles_excluded h htrace

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.shortTraceProfiles_excluded
#print axioms LeapsInBounds.Proofs.BookRamsey611.checkedThroughShortTraces_sound
