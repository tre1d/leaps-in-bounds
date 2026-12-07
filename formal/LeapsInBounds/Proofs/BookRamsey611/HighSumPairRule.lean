module

public import LeapsInBounds.Proofs.BookRamsey611.RedPageRestriction
public import LeapsInBounds.Proofs.BookRamsey611.ShortTraceCertificates

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

/-- Red edges with a large deviation sum have at most the permitted red pages. -/
def highSumPairRule : RowPairRule where
  allows p x y _ _ red t :=
    if red && decide (2 ≤ x + y) then
      decide (5 - t ≤ (if x + y = 2 then profileTotal p (fun z => if z = -4 then 1 else 0) else 0))
    else true
  sound := by
    intro A h i j _ _ _
    rcases h.binary i j with hb | hr
    · simp [hb]
    · by_cases hlarge : 2 ≤ dev A i + dev A j
      · simp [hr, hlarge, red_high_sum_page_population h hr hlarge]
      · simp [hr, hlarge]

#print axioms highSumPairRule

end LeapsInBounds.Proofs.BookRamsey611
