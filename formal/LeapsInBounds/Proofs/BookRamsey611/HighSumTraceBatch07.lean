module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch07 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 2, 10, 1, 0, 0, 0, 22], 2, [⟨-1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0))]⟩,
    ⟨0, 0, 16, [(18, .initialWeight (0)), (20, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 3, 11, 0, 0, 0, 0, 21], -1, [⟨-1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0))]⟩,
    ⟨0, 0, 16, [(18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 12, 1, 0, 0, 0, 22], 2, [⟨0, 0, 16, [(18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (1))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (1)), (20, .initialWeight (1)), (22, .initialWeight (1)), (24, .initialWeight (1))]⟩,
    ⟨1, 5, 13, [(1, .weight (-1)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 14, 0, 0, 0, 0, 21], 0, [⟨0, 0, 16, [(18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (1)), (28, .initialWeight (1))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (1)), (25, .initialWeight (1)), (27, .initialWeight (1)), (29, .initialWeight (1))]⟩,
    ⟨1, 5, 13, [(1, .weight (-1)), (3, .weight (-1))]⟩,
    ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget), (16, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 12, 0, 0, 0, 0, 21], -1, [⟨-1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0))]⟩,
    ⟨0, 0, 16, [(18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩]⟩,
  ⟨[0, 1, 0, 0, 7, 0, 0, 0, 0, 27], -3, [⟨-3, 1, 3, [(5, .initialWeight (0)), (7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨0, 0, 12, [(14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0))]⟩,
    ⟨1, 1, 9, [(11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨1, 3, 9, [(1, .weight (0))]⟩,
    ⟨0, 0, 4, [(6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨1, 5, 7, [(3, .oddRed), (9, .budget)]⟩,
    ⟨-3, 1, 0, [(1, .budget), (3, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 1, 11, 1, 0, 0, 0, 22], 2, [⟨-1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0))]⟩,
    ⟨0, 0, 16, [(18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (1)), (22, .initialWeight (1))]⟩,
    ⟨1, 5, 13, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 0, 8, 0, 0, 0, 0, 25], 1, [⟨-2, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0))]⟩,
    ⟨0, 0, 14, [(16, .initialWeight (0)), (18, .initialWeight (0))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨1, 3, 11, [(1, .weight (0))]⟩,
    ⟨-2, 0, 2, [(4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩,
    ⟨0, 0, 2, [(4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget)]⟩,
    ⟨1, 1, 0, [(3, .oddRed), (5, .weight (0)), (7, .budget), (9, .budget), (11, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch07_checked :
    highSumTraceBatch07.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch07_checked

end LeapsInBounds.Proofs.BookRamsey611
