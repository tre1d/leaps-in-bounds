module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedInitialTriangleCertificates
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates01
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates02
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates03
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates04
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates05
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates06
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates07
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates08
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates09
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates10
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates11
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates12
public import LeapsInBounds.Proofs.BookRamsey611.PrunedTriangleCertificates13

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def prunedTriangleCertificateBatches : List (List PrunedTriangleCertificate) :=
  [prunedTriangleCertificates01, prunedTriangleCertificates02, prunedTriangleCertificates03,
    prunedTriangleCertificates04, prunedTriangleCertificates05, prunedTriangleCertificates06,
    prunedTriangleCertificates07, prunedTriangleCertificates08, prunedTriangleCertificates09,
    prunedTriangleCertificates10, prunedTriangleCertificates11, prunedTriangleCertificates12,
    prunedTriangleCertificates13]

theorem all_pruned_triangle_certificates_checked :
    prunedTriangleCertificateBatches.flatten.all (prunedTriangleCertificateOK prunedTriangleStateTable) = true := by
  simp only [prunedTriangleCertificateBatches, List.flatten_cons, List.flatten_nil, List.all_append,
    List.all_nil, prunedTriangleCertificates01_checked, prunedTriangleCertificates02_checked,
    prunedTriangleCertificates03_checked, prunedTriangleCertificates04_checked,
    prunedTriangleCertificates05_checked, prunedTriangleCertificates06_checked,
    prunedTriangleCertificates07_checked, prunedTriangleCertificates08_checked,
    prunedTriangleCertificates09_checked, prunedTriangleCertificates10_checked,
    prunedTriangleCertificates11_checked, prunedTriangleCertificates12_checked,
    prunedTriangleCertificates13_checked, Bool.and_self]

def prunedTriangleCertificateProfiles : List Profile :=
  prunedTriangleCertificateBatches.flatten.map PrunedTriangleCertificate.profile

theorem prunedTriangleCertificateProfiles_count : prunedTriangleCertificateProfiles.length = 49 := rfl

def checkedThroughPrunedTriangleCertificates : List Profile :=
  checkedThroughInitialTriangleCertificates ++ prunedTriangleCertificateProfiles

theorem checkedThroughPrunedTriangleCertificates_count :
    checkedThroughPrunedTriangleCertificates.length = 832 := by
  rw [checkedThroughPrunedTriangleCertificates, List.length_append, checkedThroughInitialTriangleCertificates_count,
    prunedTriangleCertificateProfiles_count]

theorem checkedThroughPrunedTriangleCertificates_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughPrunedTriangleCertificates) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughInitialTriangleCertificates_sound h hold
  · obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hnew
    exact prunedTriangleCertificate_sound h (prunedTriangleStateTableCovers h)
      (List.all_eq_true.mp all_pruned_triangle_certificates_checked _ hmem)

#print axioms checkedThroughPrunedTriangleCertificates_sound

end LeapsInBounds.Proofs.BookRamsey611
