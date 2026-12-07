module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch02 : List ShortTraceCertificate := [
  ⟨[0, 0, 1, 3, 11, 0, 0, 0, 0, 20], -2, [⟨1, 5, 9, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 1, 9, 0, 0, 0, 0, 23], -2, [⟨1, 3, 11, [(1, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 1, 8, 0, 0, 0, 0, 25], -3, [⟨-3, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0))]⟩,
    ⟨1, 3, 11, [(1, .weight (0))]⟩,
    ⟨-3, 1, 0, [(1, .budget), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 20, 0, 0, 0, 0, 15], 0, [⟨1, 5, 11, [(1, .degree), (3, .degree)]⟩,
    ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 3, 15, 0, 0, 0, 0, 17], -1, [⟨1, 5, 11, [(1, .weight (-2)), (3, .weight (-2))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 11, 3, 0, 0, 0, 0, 21], 0, [⟨1, 3, 7, [(1, .oddRed)]⟩,
    ⟨-1, 1, 1, [(3, .budget), (5, .budget), (7, .budget)]⟩,
    ⟨0, 1, 0, [(0, .weight (0)), (2, .budget), (4, .budget), (6, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 2, 12, 0, 0, 0, 0, 20], -2, [⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 16, 0, 0, 0, 0, 17], -1, [⟨1, 5, 13, [(1, .weight (-3)), (3, .weight (-3))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch02_checked :
    highSumTraceBatch02.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch02_checked

end LeapsInBounds.Proofs.BookRamsey611
