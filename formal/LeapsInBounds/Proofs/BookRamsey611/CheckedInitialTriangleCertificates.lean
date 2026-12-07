module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedTrianglePilot
public import LeapsInBounds.Proofs.BookRamsey611.InitialTriangleCertificates01
public import LeapsInBounds.Proofs.BookRamsey611.InitialTriangleCertificates02
public import LeapsInBounds.Proofs.BookRamsey611.InitialTriangleCertificates03
public import LeapsInBounds.Proofs.BookRamsey611.InitialTriangleCertificates04
public import LeapsInBounds.Proofs.BookRamsey611.InitialTriangleCertificates05
public import LeapsInBounds.Proofs.BookRamsey611.InitialTriangleCertificates06

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def initialTriangleCertificateBatches : List (List TriangleIntegerCertificate) :=
  [initialTriangleCertificates01, initialTriangleCertificates02, initialTriangleCertificates03,
    initialTriangleCertificates04, initialTriangleCertificates05, initialTriangleCertificates06]

theorem all_initial_triangle_certificates_checked :
    initialTriangleCertificateBatches.flatten.all triangleIntegerCertificateOK = true := by
  simp only [initialTriangleCertificateBatches, List.flatten_cons, List.flatten_nil, List.all_append,
    List.all_nil, initialTriangleCertificates01_checked, initialTriangleCertificates02_checked,
    initialTriangleCertificates03_checked, initialTriangleCertificates04_checked,
    initialTriangleCertificates05_checked, initialTriangleCertificates06_checked, Bool.and_self]

def initialTriangleCertificateProfiles : List Profile :=
  initialTriangleCertificateBatches.flatten.map TriangleIntegerCertificate.profile

theorem initialTriangleCertificateProfiles_count : initialTriangleCertificateProfiles.length = 23 := rfl

def checkedThroughInitialTriangleCertificates : List Profile :=
  checkedThroughTrianglePilot ++ initialTriangleCertificateProfiles

theorem checkedThroughInitialTriangleCertificates_count :
    checkedThroughInitialTriangleCertificates.length = 783 := by
  rw [checkedThroughInitialTriangleCertificates, List.length_append, checkedThroughTrianglePilot_count,
    initialTriangleCertificateProfiles_count]

theorem checkedThroughInitialTriangleCertificates_sound {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ checkedThroughInitialTriangleCertificates) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  rcases List.mem_append.mp hp with hold | hnew
  · exact checkedThroughTrianglePilot_sound h hold
  · obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hnew
    exact triangleIntegerCertificate_sound h (List.all_eq_true.mp all_initial_triangle_certificates_checked _ hmem)

#print axioms checkedThroughInitialTriangleCertificates_sound

end LeapsInBounds.Proofs.BookRamsey611
