module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def highSumTraceBatch09 : List ShortTraceCertificate := [
  ⟨[0, 0, 1, 0, 8, 0, 0, 0, 0, 26], -2, [⟨-2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0))]⟩,
    ⟨0, 0, 12, [(14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0))]⟩,
    ⟨1, 1, 9, [(11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (1)), (33, .initialWeight (1))]⟩,
    ⟨1, 5, 9, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-2, 0, 0, [(2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩,
    ⟨0, 0, 0, [(2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨1, 5, 5, [(7, .budget), (9, .budget)]⟩,
    ⟨-2, 1, 0, [(0, .degree)]⟩]⟩,
  ⟨[0, 0, 0, 1, 9, 0, 0, 0, 0, 25], -1, [⟨-1, 1, 11, [(13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (1)), (35, .initialWeight (1)), (37, .initialWeight (1)), (39, .initialWeight (1))]⟩,
    ⟨0, 0, 12, [(14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (1)), (34, .initialWeight (1)), (36, .initialWeight (1)), (38, .initialWeight (1))]⟩,
    ⟨1, 1, 9, [(11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (1)), (31, .initialWeight (1)), (33, .initialWeight (1)), (35, .initialWeight (1)), (37, .initialWeight (1)), (39, .initialWeight (1))]⟩,
    ⟨1, 5, 9, [(1, .weight (0)), (3, .weight (0))]⟩,
    ⟨-1, 1, 3, [(5, .budget), (7, .budget), (9, .budget), (11, .budget)]⟩,
    ⟨0, 0, 2, [(4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨1, 5, 7, [(9, .budget)]⟩,
    ⟨-1, 1, 0, [(1, .oddRed), (3, .oddRed)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem highSumTraceBatch09_checked :
    highSumTraceBatch09.all (shortTraceOKWith highSumPairRule) = true := by
  decide +kernel

#print axioms highSumTraceBatch09_checked

end LeapsInBounds.Proofs.BookRamsey611
