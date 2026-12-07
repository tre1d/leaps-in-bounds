module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch08 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 1, 13, 0, 0, 0, 0, 21], -1, [⟨-1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0))]⟩,
    ⟨0, 0, 16, [(18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (1)), (27, .initialWeight (1))]⟩,
    ⟨1, 5, 13, [(1, .weight (-1)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 5, 9, 0, 0, 0, 0, 21], 1, [⟨-1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨0, 0, 16, [(18, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨1, 3, 13, [(1, .weight (0))]⟩,
    ⟨-1, 1, 1, [(3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩,
    ⟨0, 0, 0, [(2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget), (16, .budget)]⟩,
    ⟨1, 1, 0, [(3, .oddRed), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 0, 10, 0, 0, 0, 0, 24], -2, [⟨-2, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0))]⟩,
    ⟨0, 0, 14, [(16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0))]⟩,
    ⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 12, 0, 0, 0, 0, 23], 0, [⟨0, 0, 14, [(16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (1)), (30, .initialWeight (1)), (32, .initialWeight (1)), (34, .initialWeight (1))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (1)), (27, .initialWeight (1)), (29, .initialWeight (1)), (31, .initialWeight (1)), (33, .initialWeight (1)), (35, .initialWeight (1))]⟩,
    ⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 3, 9, 0, 0, 0, 0, 23], -1, [⟨-1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0))]⟩,
    ⟨0, 0, 14, [(16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0))]⟩,
    ⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 1, 9, 0, 0, 0, 0, 24], -2, [⟨-2, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0))]⟩,
    ⟨-1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0))]⟩,
    ⟨0, 0, 14, [(16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0))]⟩,
    ⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-2, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 10, 0, 0, 0, 0, 23], -1, [⟨-1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0))]⟩,
    ⟨0, 0, 14, [(16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (1)), (31, .initialWeight (1))]⟩,
    ⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 1, 11, 0, 0, 0, 0, 23], -1, [⟨-1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (1)), (33, .initialWeight (1))]⟩,
    ⟨0, 0, 14, [(16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (1)), (32, .initialWeight (1))]⟩,
    ⟨1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (1)), (29, .initialWeight (1)), (31, .initialWeight (1)), (33, .initialWeight (1))]⟩,
    ⟨1, 5, 11, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch08_checked :
    highSumTraceBatch08.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch08_checked

end LeapsInBounds.Proofs.BookRamsey611
