module

public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceCertificates

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def oddRedTraceBatch : List ShortTraceCertificate := [
  ⟨[0, 1, 0, 0, 11, 0, 0, 0, 0, 23], -3, [
    ⟨-3, 5, 7, [(1, .oddRed), (3, .oddRed)]⟩,
    ⟨0, 0, 2, [(4, .budget), (6, .budget)]⟩,
    ⟨1, 3, 3, [(1, .degree), (5, .budget), (7, .budget)]⟩,
    ⟨-3, 1, 0, [(5, .budget), (7, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 6, 1, 0, 0, 0, 0, 27], -3, [
    ⟨-3, 1, 3, [(5, .initialWeight 0), (7, .initialWeight 0)]⟩,
    ⟨1, 3, 7, [(1, .oddRed)]⟩,
    ⟨-1, 1, 5, [(7, .budget)]⟩,
    ⟨0, 0, 4, [(6, .budget)]⟩,
    ⟨1, 5, 7, [(3, .oddRed)]⟩,
    ⟨-1, 1, 3, [(5, .budget)]⟩,
    ⟨0, 0, 2, [(4, .budget)]⟩,
    ⟨1, 7, 7, [(5, .oddRed)]⟩,
    ⟨-3, 1, 0, [(1, .oddRed), (3, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem oddRedTraceBatch_checked : oddRedTraceBatch.all shortTraceOK = true := by
  decide +kernel

def oddRedTraceProfiles : List Profile :=
  oddRedTraceBatch.map shortTraceProfile

theorem oddRedTraceProfiles_nodup : oddRedTraceProfiles.Nodup := by
  decide +kernel

theorem oddRedTraceProfiles_excluded {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ oddRedTraceProfiles) :
    p ∈ parityProfiles ∧ profileOf A ≠ p :=
  checked_trace_batch_sound h _ oddRedTraceBatch_checked hp

#print axioms oddRedTraceBatch_checked
#print axioms oddRedTraceProfiles_excluded

end LeapsInBounds.Proofs.BookRamsey611
