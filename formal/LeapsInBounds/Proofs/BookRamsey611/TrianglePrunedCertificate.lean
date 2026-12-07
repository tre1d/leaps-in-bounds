module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleCertificate

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

abbrev TriangleStatePruner := Profile → ℕ → ℤ → List TriangleVertexState

structure PrunedTriangleCertificate where
  rounds : ℕ
  certificate : TriangleIntegerCertificate

def PrunedTriangleCertificate.profile (c : PrunedTriangleCertificate) : Profile :=
  c.certificate.profile

def prunedTriangleCertificateOK (prune : TriangleStatePruner) (c : PrunedTriangleCertificate) : Bool :=
  triangleIntegerCertificateOKWith (fun p => prune p c.rounds) c.certificate

theorem prunedTriangleCertificate_check_parts (prune : TriangleStatePruner) (c : PrunedTriangleCertificate)
    (hprofile : conditionalCandidateOK c.profile = true)
    (hbase : decide (profileTotal c.profile c.certificate.vertexWeights.base < 0) = true)
    (hvertices : certificateVerticesNonnegative c.profile (prune c.profile c.rounds)
      c.certificate.vertexWeights = true)
    (hpairs : certificatePairsNonnegative c.profile (triangleStateRows (prune c.profile c.rounds))
      c.certificate.vertexWeights.endpoint c.certificate.pageWeights = true)
    (htriples : certificateTriplesNonnegative c.profile c.certificate.vertexWeights.wedge
      c.certificate.pageWeights = true) : prunedTriangleCertificateOK prune c = true :=
  triangleIntegerCertificate_check_parts_with (fun p => prune p c.rounds) c.certificate
    hprofile hbase hvertices hpairs htriples

theorem prunedTriangleCertificate_sound {A : V → V → ℤ} (h : Avoiding A)
    {prune : TriangleStatePruner}
    (hcovers : ∀ rounds, triangleStateTableCovers A (prune (profileOf A) rounds))
    {c : PrunedTriangleCertificate} (hc : prunedTriangleCertificateOK prune c = true) :
    c.profile ∈ parityProfiles ∧ profileOf A ≠ c.profile :=
  triangleIntegerCertificate_sound_with h (hcovers c.rounds) hc

end LeapsInBounds.Proofs.BookRamsey611
