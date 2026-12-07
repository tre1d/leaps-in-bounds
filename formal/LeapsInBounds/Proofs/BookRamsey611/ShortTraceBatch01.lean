module

public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceCertificates

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def shortTraceBatch01 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 3, 17, 0, 0, 0, 0, 15], 0, [⟨-1, 3, 5, [(1, .weight (-4))]⟩, ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 6, 12, 0, 0, 0, 0, 17], 0, [⟨-1, 3, 5, [(1, .weight (-1))]⟩, ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 9, 7, 0, 0, 0, 0, 19], -1, [⟨1, 3, 5, [(1, .weight (0))]⟩, ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 8, 4, 0, 0, 0, 0, 22], -2, [⟨1, 3, 5, [(1, .weight (0))]⟩, ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 4, 6, 0, 0, 0, 0, 23], -2, [⟨1, 3, 5, [(1, .weight (0))]⟩, ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 4, 5, 0, 0, 0, 0, 25], -3, [⟨1, 3, 5, [(1, .weight (0))]⟩, ⟨-3, 1, 0, [(1, .budget), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 18, 1, 0, 0, 0, 16], 1, [⟨0, 2, 6, [(0, .blocked)]⟩, ⟨1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 2, 14, 0, 0, 0, 0, 18], -1, [⟨-2, 4, 4, [(0, .weight (-1)), (2, .weight (-1))]⟩, ⟨-1, 1, 0, [(1, .weight (-1)), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 5, 9, 0, 0, 0, 0, 20], -1, [⟨-2, 4, 4, [(0, .weight (0)), (2, .weight (0))]⟩, ⟨-1, 1, 0, [(1, .weight (0)), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 1, 11, 0, 0, 0, 0, 21], -1, [⟨-2, 4, 4, [(0, .weight (0)), (2, .weight (0))]⟩, ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 3, 0, 8, 0, 0, 0, 0, 24], 0, [⟨-2, 4, 4, [(0, .weight (0)), (2, .weight (0))]⟩, ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 0, 3, 2, 4, 0, 0, 0, 0, 26], -2, [⟨1, 3, 7, [(1, .weight (0))]⟩, ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem shortTraceBatch01_checked : shortTraceBatch01.all shortTraceOK = true := by
  decide +kernel

#print axioms shortTraceBatch01_checked

end LeapsInBounds.Proofs.BookRamsey611
