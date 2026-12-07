module

public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceCertificates

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def shortTraceBatch16 : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 1, 3, 0, 0, 0, 0, 31], 1, [⟨-1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (0)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1)), (43, .initialWeight (-1)), (45, .initialWeight (-1)), (47, .initialWeight (-1)), (49, .initialWeight (-1)), (51, .initialWeight (-1)), (53, .initialWeight (-1)), (55, .initialWeight (-1)), (57, .initialWeight (-1))]⟩, ⟨0, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (0)), (36, .initialWeight (0)), (38, .initialWeight (-1)), (40, .initialWeight (-1)), (42, .initialWeight (-1)), (44, .initialWeight (-1)), (46, .initialWeight (-1)), (48, .initialWeight (-1)), (50, .initialWeight (-1)), (52, .initialWeight (-1)), (54, .initialWeight (-1)), (56, .initialWeight (-1))]⟩, ⟨1, 1, 3, [(5, .initialWeight (0)), (7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (1)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1)), (43, .initialWeight (-1)), (45, .initialWeight (-1)), (47, .initialWeight (-1)), (49, .initialWeight (-1)), (51, .initialWeight (-1)), (53, .initialWeight (-1)), (55, .initialWeight (-1)), (57, .initialWeight (-1))]⟩, ⟨-1, 5, 5, [(1, .weight (0)), (3, .weight (0))]⟩, ⟨0, 2, 6, [(0, .weight (0))]⟩, ⟨1, 1, 0, [(1, .budget), (3, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem shortTraceBatch16_checked : shortTraceBatch16.all shortTraceOK = true := by
  decide +kernel

#print axioms shortTraceBatch16_checked

end LeapsInBounds.Proofs.BookRamsey611
