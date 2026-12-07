module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch04 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 4, 12, 0, 0, 0, 0, 19], -1, [⟨1, 5, 15, [(1, .weight (-1)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 5, 7, 1, 0, 0, 0, 22], 2, [⟨1, 1, 13, [(15, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0))]⟩,
    ⟨1, 3, 13, [(1, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .degree), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 0, 14, 0, 0, 0, 0, 20], -2, [⟨1, 5, 15, [(1, .weight (-1)), (3, .weight (-1))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 3, 9, 0, 0, 0, 0, 22], -2, [⟨-2, 0, 12, [(14, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0))]⟩,
    ⟨1, 3, 13, [(1, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 6, 2, 0, 0, 0, 0, 25], 1, [⟨1, 3, 7, [(1, .oddRed)]⟩,
    ⟨-2, 0, 2, [(4, .budget), (6, .budget)]⟩,
    ⟨-1, 1, 3, [(5, .budget), (7, .budget)]⟩,
    ⟨0, 0, 2, [(4, .budget), (6, .budget)]⟩,
    ⟨1, 1, 0, [(3, .oddRed), (5, .weight (0)), (7, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 0, 9, 0, 0, 0, 0, 25], -3, [⟨-3, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0))]⟩,
    ⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-3, 1, 0, [(1, .budget), (3, .budget), (5, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 18, 0, 0, 0, 0, 17], 0, [⟨1, 5, 17, [(1, .weight (-4)), (3, .weight (-4))]⟩,
    ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget), (16, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 3, 7, 2, 0, 0, 0, 23], 2, [⟨1, 1, 13, [(15, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch04_checked :
    highSumTraceBatch04.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch04_checked

end LeapsInBounds.Proofs.BookRamsey611
