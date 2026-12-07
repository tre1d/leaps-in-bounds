module

public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceCertificates

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def conditionalColorRule : RowPairRule where
  allows p x y _ _ red _ := conditionalColorOK p x y red
  sound := by
    intro A h i j hne _ _
    exact conditionalColorOK_of_avoiding h hne

def conditionalColorTraceBatch : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 3, 1, 0, 0, 0, 0, 31], 1, [⟨-1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (-1)), (35, .initialWeight (-1)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1)), (43, .initialWeight (-1)), (45, .initialWeight (-1)), (47, .initialWeight (-1)), (49, .initialWeight (-1)), (51, .initialWeight (-1)), (53, .initialWeight (-1))]⟩,
    ⟨0, 0, 6, [(8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (-1)), (36, .initialWeight (-1)), (38, .initialWeight (-1)), (40, .initialWeight (-1)), (42, .initialWeight (-1)), (44, .initialWeight (-1)), (46, .initialWeight (-1)), (48, .initialWeight (-1)), (50, .initialWeight (-1)), (52, .initialWeight (-1))]⟩,
    ⟨1, 1, 3, [(5, .initialWeight (0)), (7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (-1)), (35, .initialWeight (-1)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1)), (43, .initialWeight (-1)), (45, .initialWeight (-1)), (47, .initialWeight (-1)), (49, .initialWeight (-1)), (51, .initialWeight (-1)), (53, .initialWeight (-1))]⟩,
    ⟨1, 1, 0, [(1, .oddRed), (3, .weight (0))]⟩]⟩,
  ⟨[0, 0, 1, 0, 4, 0, 0, 0, 0, 30], 1, [⟨-2, 0, 4, [(6, .initialWeight (0)), (8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (-1)), (36, .initialWeight (-1)), (38, .initialWeight (-1)), (40, .initialWeight (-1)), (42, .initialWeight (-1)), (44, .initialWeight (-1))]⟩,
    ⟨0, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (0)), (36, .initialWeight (0)), (38, .initialWeight (1)), (40, .initialWeight (-1)), (42, .initialWeight (-1)), (44, .initialWeight (-1))]⟩,
    ⟨1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (1)), (37, .initialWeight (1)), (39, .initialWeight (-1)), (41, .initialWeight (-1)), (43, .initialWeight (-1)), (45, .initialWeight (-1))]⟩,
    ⟨-2, 4, 4, [(0, .weight (0)), (2, .weight (0))]⟩,
    ⟨1, 1, 1, [(3, .weight (0)), (5, .weight (0))]⟩,
    ⟨0, 4, 8, [(0, .blocked), (2, .weight (0))]⟩,
    ⟨1, 1, 0, [(1, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 1, 3, 0, 0, 0, 0, 30], 1, [⟨-2, 0, 4, [(6, .initialWeight (0)), (8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (-1)), (34, .initialWeight (-1)), (36, .initialWeight (-1)), (38, .initialWeight (-1)), (40, .initialWeight (-1)), (42, .initialWeight (-1))]⟩,
    ⟨-1, 1, 7, [(9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (0)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1)), (43, .initialWeight (-1))]⟩,
    ⟨0, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (0)), (36, .initialWeight (0)), (38, .initialWeight (-1)), (40, .initialWeight (-1)), (42, .initialWeight (-1))]⟩,
    ⟨1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (0)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1)), (43, .initialWeight (-1))]⟩,
    ⟨-2, 2, 4, [(0, .weight (0))]⟩,
    ⟨-1, 3, 7, [(1, .weight (0))]⟩,
    ⟨1, 1, 1, [(3, .weight (0)), (5, .weight (0))]⟩,
    ⟨0, 2, 8, [(0, .blocked)]⟩,
    ⟨1, 1, 0, [(1, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 2, 2, 0, 0, 0, 0, 30], 1, [⟨-2, 0, 4, [(6, .initialWeight (0)), (8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (-1)), (32, .initialWeight (-1)), (34, .initialWeight (-1)), (36, .initialWeight (-1)), (38, .initialWeight (-1)), (40, .initialWeight (-1))]⟩,
    ⟨-1, 1, 7, [(9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (-1)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1))]⟩,
    ⟨0, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (0)), (36, .initialWeight (-1)), (38, .initialWeight (-1)), (40, .initialWeight (-1))]⟩,
    ⟨1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (-1)), (37, .initialWeight (-1)), (39, .initialWeight (-1)), (41, .initialWeight (-1))]⟩,
    ⟨1, 1, 1, [(3, .weight (0)), (5, .weight (0))]⟩,
    ⟨-2, 2, 4, [(0, .blocked)]⟩,
    ⟨0, 2, 8, [(0, .blocked)]⟩,
    ⟨1, 1, 0, [(1, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 3, 1, 0, 0, 0, 0, 30], 1, [⟨-2, 0, 4, [(6, .initialWeight (0)), (8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (-1)), (30, .initialWeight (-1)), (32, .initialWeight (-1)), (34, .initialWeight (-1)), (36, .initialWeight (-1)), (38, .initialWeight (-1))]⟩,
    ⟨-1, 1, 7, [(9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (-1)), (35, .initialWeight (-1)), (37, .initialWeight (-1)), (39, .initialWeight (-1))]⟩,
    ⟨0, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (-1)), (36, .initialWeight (-1)), (38, .initialWeight (-1))]⟩,
    ⟨1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (-1)), (35, .initialWeight (-1)), (37, .initialWeight (-1)), (39, .initialWeight (-1))]⟩,
    ⟨1, 1, 1, [(3, .weight (0)), (5, .weight (0))]⟩,
    ⟨-2, 2, 4, [(0, .blocked)]⟩,
    ⟨0, 2, 8, [(0, .blocked)]⟩,
    ⟨1, 1, 0, [(1, .budget)]⟩]⟩,
  ⟨[0, 0, 2, 0, 2, 0, 0, 0, 0, 31], 1, [⟨-2, 0, 4, [(6, .initialWeight (0)), (8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (-1)), (34, .initialWeight (-1)), (36, .initialWeight (-1))]⟩,
    ⟨0, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (0)), (36, .initialWeight (0))]⟩,
    ⟨1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (0)), (37, .initialWeight (-1))]⟩,
    ⟨1, 1, 0, [(1, .weight (0)), (3, .weight (0)), (5, .weight (0))]⟩]⟩,
  ⟨[0, 0, 2, 1, 1, 0, 0, 0, 0, 31], 1, [⟨-2, 0, 4, [(6, .initialWeight (0)), (8, .initialWeight (0)), (10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (-1)), (32, .initialWeight (-1)), (34, .initialWeight (-1))]⟩,
    ⟨-1, 1, 7, [(9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (-1))]⟩,
    ⟨0, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0)), (20, .initialWeight (0)), (22, .initialWeight (0)), (24, .initialWeight (0)), (26, .initialWeight (0)), (28, .initialWeight (0)), (30, .initialWeight (0)), (32, .initialWeight (0)), (34, .initialWeight (0))]⟩,
    ⟨1, 1, 5, [(7, .initialWeight (0)), (9, .initialWeight (0)), (11, .initialWeight (0)), (13, .initialWeight (0)), (15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0)), (21, .initialWeight (0)), (23, .initialWeight (0)), (25, .initialWeight (0)), (27, .initialWeight (0)), (29, .initialWeight (0)), (31, .initialWeight (0)), (33, .initialWeight (0)), (35, .initialWeight (-1))]⟩,
    ⟨1, 1, 0, [(1, .weight (0)), (3, .weight (0)), (5, .weight (0))]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem conditionalColorTraceBatch_checked :
    conditionalColorTraceBatch.all (shortTraceOKWith conditionalColorRule) = true := by
  decide +kernel

def conditionalColorTraceProfiles : List Profile :=
  conditionalColorTraceBatch.map shortTraceProfile

theorem conditionalColorTraceProfiles_count : conditionalColorTraceProfiles.length = 7 := rfl

theorem conditionalColorTraceProfiles_excluded {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ conditionalColorTraceProfiles) : p ∈ parityProfiles ∧ profileOf A ≠ p :=
  checked_trace_batch_sound_with h conditionalColorRule _ conditionalColorTraceBatch_checked hp

#print axioms conditionalColorTraceBatch_checked
#print axioms conditionalColorTraceProfiles_excluded

end LeapsInBounds.Proofs.BookRamsey611
