module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedOddRedTraces

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def trianglePageTraceBatch : List ShortTraceCertificate := [
  ⟨[0, 0, 0, 0, 8, 3, 0, 0, 0, 24], 0, [⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0))]⟩,
    ⟨2, 6, 8, [(0, .weight (0)), (2, .weight (0)), (4, .weight (0))]⟩,
    ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget), (16, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 12, 2, 0, 0, 0, 21], 1, [⟨2, 0, 10, [(12, .initialWeight (0)), (14, .initialWeight (0))]⟩,
    ⟨2, 6, 10, [(0, .weight (-1)), (2, .weight (-1)), (4, .weight (0))]⟩,
    ⟨0, 0, 2, [(4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget), (14, .budget)]⟩,
    ⟨1, 1, 0, [(1, .oddRed), (3, .oddRed), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 16, 1, 0, 0, 0, 18], 1, [⟨2, 12, 12, [(0, .weight (-4)), (2, .weight (-4)), (4, .weight (-4)), (6, .weight (-4)), (8, .weight (-4)), (10, .weight (-4))]⟩,
    ⟨0, 0, 0, [(2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨1, 1, 0, [(1, .blocked), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 0, 22, 0, 0, 0, 0, 13], 0, [⟨1, 5, 5, [(1, .oddRed), (3, .oddRed)]⟩,
    ⟨0, 1, 0, [(0, .budget), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 1, 7, 3, 0, 0, 0, 24], -1, [⟨1, 1, 13, [(15, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0))]⟩,
    ⟨2, 6, 8, [(0, .weight (0)), (2, .weight (0)), (4, .weight (0))]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 1, 9, 2, 0, 0, 0, 23], 2, [⟨-1, 1, 15, [(17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨0, 0, 16, [(18, .initialWeight (0))]⟩,
    ⟨1, 1, 13, [(15, .initialWeight (0)), (17, .initialWeight (0)), (19, .initialWeight (0))]⟩,
    ⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0)), (14, .initialWeight (0)), (16, .initialWeight (0)), (18, .initialWeight (0))]⟩,
    ⟨2, 6, 8, [(0, .weight (0)), (2, .weight (0)), (4, .weight (0))]⟩,
    ⟨-1, 1, 7, [(9, .budget), (11, .budget), (13, .budget), (15, .budget)]⟩,
    ⟨0, 0, 6, [(8, .budget), (10, .budget), (12, .budget), (14, .budget), (16, .budget)]⟩,
    ⟨1, 3, 7, [(1, .oddRed), (9, .budget), (11, .budget), (13, .budget)]⟩,
    ⟨2, 1, 0, [(6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 1, 11, 2, 0, 0, 0, 21], 1, [⟨2, 0, 10, [(12, .initialWeight (0))]⟩,
    ⟨2, 6, 10, [(0, .weight (-1)), (2, .weight (0)), (4, .weight (0))]⟩,
    ⟨-1, 1, 1, [(3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩,
    ⟨0, 0, 0, [(2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨1, 1, 0, [(1, .blocked), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 6, 3, 0, 0, 0, 24], 1, [⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0))]⟩,
    ⟨2, 4, 8, [(0, .weight (0)), (2, .weight (0))]⟩,
    ⟨-1, 1, 1, [(3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩,
    ⟨0, 0, 0, [(2, .budget), (4, .budget), (6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨1, 1, 0, [(1, .blocked), (3, .budget), (5, .budget), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩]⟩,
  ⟨[0, 0, 0, 2, 18, 0, 0, 0, 0, 15], -1, [⟨1, 3, 7, [(1, .oddRed)]⟩,
    ⟨-1, 1, 0, [(1, .budget), (3, .budget), (5, .budget), (7, .budget)]⟩]⟩,
  ⟨[0, 0, 1, 0, 8, 2, 0, 0, 0, 24], 2, [⟨2, 0, 8, [(10, .initialWeight (0)), (12, .initialWeight (0))]⟩,
    ⟨2, 4, 8, [(0, .weight (0)), (2, .weight (0))]⟩,
    ⟨-2, 0, 4, [(6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨0, 0, 4, [(6, .budget), (8, .budget), (10, .budget), (12, .budget)]⟩,
    ⟨1, 5, 5, [(1, .oddRed), (3, .oddRed), (7, .budget), (9, .budget), (11, .budget), (13, .budget)]⟩,
    ⟨2, 1, 0, [(4, .budget), (6, .budget), (8, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem trianglePageTraceBatch_checked :
    trianglePageTraceBatch.all (shortTraceOKWith trianglePairRule) = true := by
  decide +kernel

def trianglePageTraceProfiles : List Profile :=
  trianglePageTraceBatch.map shortTraceProfile

theorem trianglePageTraceProfiles_count : trianglePageTraceProfiles.length = 10 := rfl

theorem trianglePageTraceProfiles_excluded {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ trianglePageTraceProfiles) : p ∈ parityProfiles ∧ profileOf A ≠ p :=
  checked_trace_batch_sound_with h trianglePairRule _ trianglePageTraceBatch_checked hp

def checkedThroughTrianglePageTraces : List Profile :=
  checkedThroughOddRedTraces ++ trianglePageTraceProfiles

theorem checkedThroughTrianglePageTraces_count : checkedThroughTrianglePageTraces.length = 677 := by
  rw [checkedThroughTrianglePageTraces, List.length_append, checkedThroughOddRedTraces_count,
    trianglePageTraceProfiles_count]

theorem checkedThroughTrianglePageTraces_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughTrianglePageTraces) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughOddRedTraces_sound h hold
  · exact trianglePageTraceProfiles_excluded h hnew

#print axioms trianglePageTraceBatch_checked
#print axioms checkedThroughTrianglePageTraces_sound

end LeapsInBounds.Proofs.BookRamsey611
