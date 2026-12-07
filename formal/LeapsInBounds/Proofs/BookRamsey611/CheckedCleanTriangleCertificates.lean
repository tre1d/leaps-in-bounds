module

public import LeapsInBounds.Proofs.BookRamsey611.CleanTriangleCertificates01
public import LeapsInBounds.Proofs.BookRamsey611.CleanTriangleCertificates02
public import LeapsInBounds.Proofs.BookRamsey611.CleanTriangleCertificates03

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

def cleanTriangleCertificateBatches : List (List CleanTriangleCertificate) :=
  [cleanTriangleCertificates01, cleanTriangleCertificates02, cleanTriangleCertificates03]

theorem all_clean_triangle_certificates_checked :
    cleanTriangleCertificateBatches.flatten.all (cleanTriangleCertificateOK rangePrunedTriangleStateTable) = true := by
  simp only [cleanTriangleCertificateBatches, List.flatten_cons, List.flatten_nil, List.all_append,
    List.all_nil, cleanTriangleCertificates01_checked, cleanTriangleCertificates02_checked,
    cleanTriangleCertificates03_checked, Bool.and_self]

def cleanTriangleCertificateProfiles : List Profile :=
  cleanTriangleCertificateBatches.flatten.map CleanTriangleCertificate.profile

theorem cleanTriangleCertificateProfiles_count : cleanTriangleCertificateProfiles.length = 9 := rfl

theorem checked_clean_triangle_certificate {A : V → V → ℤ} (h : Avoiding A)
    {c : CleanTriangleCertificate} (hc : c ∈ cleanTriangleCertificateBatches.flatten)
    (hp : profileOf A = c.profile) : c.cleanMax < cleanVertexCount A := by
  have hcheck := List.all_eq_true.mp all_clean_triangle_certificates_checked _ hc
  exact (cleanTriangleCertificate_sound h (rangePrunedTriangleStateTableCovers h) hcheck).2 hp

#print axioms checked_clean_triangle_certificate

end LeapsInBounds.Proofs.BookRamsey611
