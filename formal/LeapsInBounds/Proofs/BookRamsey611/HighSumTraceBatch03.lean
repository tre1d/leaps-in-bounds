module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch03 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 3, 11, 1, 0, 0, 0, 20], 2, [⟨2, 0, 10, [(12, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (-1)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 4, 6, 2, 0, 0, 0, 23], 2, [⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 5, 11, 0, 0, 0, 0, 19], -1, [⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 1, 13, 0, 0, 0, 0, 20], -2, [⟨1, 5, 13, [(1, .weight (-1)), (3, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 2, 8, 1, 0, 0, 0, 23], 2, [⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 0, 10, 0, 0, 0, 0, 23], -2, [⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 1, 17, 0, 0, 0, 0, 17], -1, [⟨1, 5, 15, [(1, .weight (-4)), (3, .weight (-4))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 12, 1, 0, 0, 0, 20], 2, [⟨2, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0))]⟩,
    ⟨1, 5, 15, [(1, .weight (-1)), (3, .weight (-1))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch03_checked :
    highSumTraceBatch03.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch03_checked

end LeapsInBounds.Proofs.BookRamsey611
