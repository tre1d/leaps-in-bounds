module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedPrunedTriangleCertificates
public import LeapsInBounds.Proofs.BookRamsey611.RangeTriangleCertificates01
public import LeapsInBounds.Proofs.BookRamsey611.RangeTriangleCertificates02
public import LeapsInBounds.Proofs.BookRamsey611.RangeTriangleCertificates03
public import LeapsInBounds.Proofs.BookRamsey611.RangeTriangleCertificates04
public import LeapsInBounds.Proofs.BookRamsey611.RangeTriangleCertificates05
public import LeapsInBounds.Proofs.BookRamsey611.RangeTriangleCertificates06

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def rangeTriangleCertificateBatches : List (List PrunedTriangleCertificate) :=
  [rangeTriangleCertificates01, rangeTriangleCertificates02, rangeTriangleCertificates03,
    rangeTriangleCertificates04, rangeTriangleCertificates05, rangeTriangleCertificates06]

theorem all_range_triangle_certificates_checked :
    rangeTriangleCertificateBatches.flatten.all (prunedTriangleCertificateOK rangePrunedTriangleStateTable) = true := by
  simp only [rangeTriangleCertificateBatches, List.flatten_cons, List.flatten_nil, List.all_append,
    List.all_nil, rangeTriangleCertificates01_checked, rangeTriangleCertificates02_checked,
    rangeTriangleCertificates03_checked, rangeTriangleCertificates04_checked,
    rangeTriangleCertificates05_checked, rangeTriangleCertificates06_checked, Bool.and_self]

def rangeTriangleCertificateProfiles : List Profile :=
  rangeTriangleCertificateBatches.flatten.map PrunedTriangleCertificate.profile

theorem rangeTriangleCertificateProfiles_count : rangeTriangleCertificateProfiles.length = 22 := rfl

def checkedThroughRangeTriangleCertificates : List Profile :=
  checkedThroughPrunedTriangleCertificates ++ rangeTriangleCertificateProfiles

theorem checkedThroughRangeTriangleCertificates_count :
    checkedThroughRangeTriangleCertificates.length = 854 := by
  rw [checkedThroughRangeTriangleCertificates, List.length_append, checkedThroughPrunedTriangleCertificates_count,
    rangeTriangleCertificateProfiles_count]

theorem checkedThroughRangeTriangleCertificates_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughRangeTriangleCertificates) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughPrunedTriangleCertificates_sound h hold
  · obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hnew
    exact prunedTriangleCertificate_sound h (rangePrunedTriangleStateTableCovers h)
      (List.all_eq_true.mp all_range_triangle_certificates_checked _ hmem)

#print axioms checkedThroughRangeTriangleCertificates_sound

end LeapsInBounds.Proofs.BookRamsey611
