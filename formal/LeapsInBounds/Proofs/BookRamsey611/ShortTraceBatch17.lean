module

public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceCertificates

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def shortTraceBatch17 : List ShortTraceCertificate := [
  ⟨[0, 0, 4, 1, 1, 0, 0, 0, 0, 29], 1, [⟨1, 3, 7, [(1, .weight (0))]⟩, ⟨-2, 0, 4, [(6, .budget)]⟩, ⟨-1, 1, 5, [(7, .budget)]⟩, ⟨0, 0, 4, [(6, .budget)]⟩, ⟨1, 5, 7, [(3, .weight (0))]⟩, ⟨-2, 0, 2, [(4, .budget)]⟩, ⟨-1, 1, 3, [(5, .budget)]⟩, ⟨0, 2, 2, [(0, .weight (0)), (4, .budget)]⟩, ⟨1, 1, 0, [(5, .budget), (7, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 6, 6, 1, 0, 0, 0, 22], 2, [⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0))]⟩, ⟨2, 2, 8, [(0, .weight (0))]⟩, ⟨-1, 1, 11, [(13, .budget)]⟩, ⟨0, 0, 10, [(12, .budget)]⟩, ⟨1, 1, 11, [(13, .budget)]⟩, ⟨2, 4, 8, [(2, .weight (0))]⟩, ⟨-1, 1, 9, [(11, .budget)]⟩, ⟨0, 0, 8, [(10, .budget)]⟩, ⟨1, 1, 9, [(11, .budget)]⟩, ⟨2, 6, 8, [(4, .weight (0))]⟩, ⟨-1, 1, 7, [(9, .budget)]⟩, ⟨0, 0, 6, [(8, .budget)]⟩, ⟨1, 1, 7, [(9, .budget)]⟩, ⟨2, 8, 8, [(6, .weight (1))]⟩, ⟨-1, 1, 5, [(7, .budget)]⟩, ⟨0, 0, 4, [(6, .budget)]⟩, ⟨1, 1, 5, [(7, .budget)]⟩, ⟨2, 1, 0, [(8, .weight (1))]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem shortTraceBatch17_checked : shortTraceBatch17.all shortTraceOK = true := by
  decide +kernel

#print axioms shortTraceBatch17_checked

end LeapsInBounds.Proofs.BookRamsey611
