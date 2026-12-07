module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch01 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 8, 8, 0, 0, 0, 0, 19], -1, [⟨1, 3, 7, [(1, .oddRed)]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 7, 5, 0, 0, 0, 0, 22], -2, [⟨1, 3, 7, [(1, .oddRed)]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 3, 6, 0, 0, 0, 0, 25], -3, [⟨-3, 1, 5, [(7, .initialWeight (0))]⟩,
    ⟨1, 3, 7, [(1, .oddRed)]⟩,
    ⟨-3, 1, 0, [(1, .budget), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 5, 13, 0, 0, 0, 0, 17], -1, [⟨1, 5, 7, [(1, .oddRed), (3, .weight (-1))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 1, 19, 0, 0, 0, 0, 15], -1, [⟨1, 5, 9, [(1, .degree), (3, .degree)]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 4, 14, 0, 0, 0, 0, 17], -1, [⟨1, 5, 9, [(1, .weight (-1)), (3, .weight (-1))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 6, 10, 0, 0, 0, 0, 19], -1, [⟨1, 3, 11, [(1, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 0, 16, 0, 0, 0, 0, 18], -2, [⟨1, 5, 9, [(1, .weight (-3)), (3, .weight (-3))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch01_checked :
    highSumTraceBatch01.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch01_checked

end LeapsInBounds.Proofs.BookRamsey611
