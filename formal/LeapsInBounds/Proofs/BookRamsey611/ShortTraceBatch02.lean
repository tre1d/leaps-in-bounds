module

public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceCertificates

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def shortTraceBatch02 : List ShortTraceCertificate := [
  ⟨[0, 0, 3, 3, 3, 0, 0, 0, 0, 26], -2, [⟨1, 5, 5, [(1, .weight (0)), (3, .weight (0))]⟩, ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 1, 1, 3, 2, 0, 0, 0, 0, 28], -3, [⟨-3, 1, 3, [(5, .initialWeight (0))]⟩, ⟨1, 5, 5, [(1, .weight (0)), (3, .weight (0))]⟩, ⟨-3, 1, 0, [(1, .budget), (3, .budget)]⟩]⟩,
  ⟨[0, 1, 2, 1, 0, 0, 0, 0, 0, 31], -3, [⟨-3, 1, 1, [(3, .initialWeight (0)), (5, .initialWeight (0)), (7, .initialWeight (0))]⟩, ⟨0, 2, 6, [(0, .blocked)]⟩, ⟨-3, 1, 0, [(1, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 12, 2, 0, 0, 0, 0, 21], 0, [⟨1, 3, 5, [(1, .weight (1))]⟩, ⟨-1, 1, 1, [(3, .budget), (5, .budget)]⟩, ⟨0, 1, 0, [(0, .weight (0)), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 7, 1, 0, 0, 0, 0, 25], 1, [⟨1, 3, 5, [(1, .weight (0))]⟩, ⟨-2, 0, 2, [(4, .budget)]⟩, ⟨-1, 1, 3, [(5, .budget)]⟩, ⟨0, 0, 2, [(4, .budget)]⟩, ⟨1, 1, 0, [(3, .weight (0)), (5, .weight (0))]⟩]⟩,
  ⟨[0, 1, 1, 0, 7, 0, 0, 0, 0, 26], 1, [⟨-2, 4, 4, [(0, .weight (0)), (2, .weight (0))]⟩, ⟨0, 0, 0, [(2, .budget), (4, .budget)]⟩, ⟨1, 1, 0, [(1, .blocked), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 1, 10, 0, 0, 0, 0, 23], 1, [⟨-3, 3, 5, [(1, .weight (0))]⟩, ⟨-1, 3, 3, [(1, .weight (0)), (5, .budget)]⟩, ⟨0, 0, 0, [(2, .budget), (4, .budget)]⟩, ⟨1, 1, 0, [(1, .blocked), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 1, 1, 2, 3, 0, 0, 0, 0, 28], -2, [⟨-3, 1, 3, [(5, .initialWeight (0)), (7, .initialWeight (0))]⟩, ⟨1, 3, 7, [(1, .weight (0))]⟩, ⟨-3, 1, 1, [(3, .budget)]⟩, ⟨-2, 1, 0, [(0, .weight (0)), (2, .budget), (4, .budget), (6, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 0, 12, 0, 0, 0, 0, 21], -2, [⟨-2, 2, 6, [(0, .weight (0))]⟩, ⟨0, 0, 2, [(4, .budget), (6, .budget)]⟩, ⟨1, 3, 3, [(1, .degree), (5, .budget), (7, .budget)]⟩, ⟨-2, 1, 0, [(2, .budget), (4, .budget), (6, .budget)]⟩]⟩,
  ⟨[0, 1, 1, 3, 0, 0, 0, 0, 0, 30], -3, [⟨-3, 1, 1, [(3, .initialWeight (0)), (5, .initialWeight (0)), (7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0))]⟩, ⟨-2, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0))]⟩, ⟨-1, 1, 9, [(11, .initialWeight (0))]⟩, ⟨0, 2, 10, [(0, .blocked)]⟩, ⟨-3, 1, 0, [(1, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 4, 10, 0, 0, 0, 0, 20], 0, [⟨-2, 2, 6, [(0, .weight (0))]⟩, ⟨-1, 1, 5, [(7, .budget)]⟩, ⟨0, 0, 4, [(6, .budget)]⟩, ⟨1, 1, 5, [(7, .budget)]⟩, ⟨-2, 4, 6, [(2, .weight (0))]⟩, ⟨-1, 3, 3, [(1, .weight (0)), (5, .budget)]⟩, ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 6, 4, 0, 0, 0, 25], 1, [⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0))]⟩, ⟨0, 4, 12, [(0, .weight (0)), (2, .weight (0))]⟩, ⟨1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 7, 1, 2, 0, 0, 0, 25], 1, [⟨1, 1, 11, [(13, .initialWeight (0))]⟩, ⟨2, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0))]⟩, ⟨0, 2, 12, [(0, .blocked)]⟩, ⟨1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 9, 1, 1, 0, 0, 0, 24], 1, [⟨1, 1, 11, [(13, .initialWeight (0))]⟩, ⟨2, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0))]⟩, ⟨0, 2, 12, [(0, .blocked)]⟩, ⟨1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 3, 7, 0, 0, 0, 0, 23], -2, [⟨-2, 2, 6, [(0, .weight (0))]⟩, ⟨-1, 1, 3, [(5, .budget), (7, .budget)]⟩, ⟨0, 0, 2, [(4, .budget), (6, .budget)]⟩, ⟨1, 3, 3, [(1, .degree), (5, .budget), (7, .budget)]⟩, ⟨-2, 1, 0, [(2, .budget), (4, .budget), (6, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 1, 15, 0, 0, 0, 0, 18], 1, [⟨-2, 2, 6, [(0, .weight (-1))]⟩, ⟨-1, 1, 5, [(7, .budget)]⟩, ⟨0, 0, 4, [(6, .budget)]⟩, ⟨1, 1, 5, [(7, .budget)]⟩, ⟨-2, 4, 6, [(2, .weight (-1))]⟩, ⟨-1, 3, 3, [(1, .weight (-2)), (5, .budget)]⟩, ⟨0, 0, 0, [(2, .budget), (4, .budget)]⟩, ⟨1, 1, 0, [(1, .blocked), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 3, 1, 4, 0, 0, 0, 27], 0, [⟨1, 1, 11, [(13, .initialWeight (0))]⟩, ⟨2, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0))]⟩, ⟨-1, 7, 13, [(1, .weight (0)), (3, .weight (0)), (5, .weight (0))]⟩, ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 6, 2, 2, 0, 0, 0, 25], 1, [⟨-1, 1, 13, [(15, .initialWeight (0))]⟩, ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0))]⟩, ⟨2, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0))]⟩, ⟨0, 2, 14, [(0, .blocked)]⟩, ⟨1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 8, 2, 1, 0, 0, 0, 24], 1, [⟨-1, 1, 13, [(15, .initialWeight (0))]⟩, ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0))]⟩, ⟨2, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0))]⟩, ⟨0, 2, 14, [(0, .blocked)]⟩, ⟨1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 5, 0, 0, 0, 0, 0, 29], -3, [⟨-3, 1, 1, [(3, .initialWeight (0)), (5, .initialWeight (0)), (7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0))]⟩, ⟨-1, 1, 9, [(11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0))]⟩, ⟨0, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0))]⟩, ⟨0, 2, 10, [(0, .blocked)]⟩, ⟨-3, 1, 0, [(1, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem shortTraceBatch02_checked : shortTraceBatch02.all shortTraceOK = true := by
  decide +kernel

#print axioms shortTraceBatch02_checked

end LeapsInBounds.Proofs.BookRamsey611
