module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch05 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 1, 13, 1, 0, 0, 0, 20], 2, [⟨1, 1, 15, [(17, .initialWeight (0))]⟩,
    ⟨2, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0))]⟩,
    ⟨1, 5, 15, [(1, .weight (-1)), (3, .weight (-1))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 3, 13, 0, 0, 0, 0, 19], -1, [⟨1, 1, 15, [(17, .initialWeight (0))]⟩,
    ⟨1, 5, 15, [(1, .weight (-1)), (3, .weight (-1))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget), (17, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 1, 9, 1, 0, 0, 0, 23], 2, [⟨-2, 0, 12, [(14, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 14, 1, 0, 0, 0, 20], 2, [⟨1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨2, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (1)), (18, .initialWeight (1))]⟩,
    ⟨1, 5, 15, [(1, .weight (-2)), (3, .weight (-1))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 8, 2, 0, 0, 0, 23], 2, [⟨-1, 1, 15, [(17, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 14, 0, 0, 0, 0, 19], -1, [⟨-1, 1, 17, [(19, .initialWeight (0))]⟩,
    ⟨1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨1, 5, 15, [(1, .weight (-1)), (3, .weight (-1))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget), (17, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 4, 8, 1, 0, 0, 0, 22], 2, [⟨-1, 1, 15, [(17, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 2, 10, 0, 0, 0, 0, 22], -2, [⟨-2, 0, 12, [(14, .initialWeight (0)), (16, .initialWeight (0))]⟩,
    ⟨-1, 1, 15, [(17, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch05_checked :
    highSumTraceBatch05.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch05_checked

end LeapsInBounds.Proofs.BookRamsey611
