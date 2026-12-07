module

public import LeapsInBounds.Proofs.BookRamsey611.TrianglePrunedCertificate

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

/-- Vertices of zero deviation and zero row deficit. -/
def cleanVertices (A : V → V → ℤ) : Finset V :=
  Finset.univ.filter fun i => dev A i = 0 ∧ rowDeficit A i = 0

def cleanVertexCount (A : V → V → ℤ) : ℕ := (cleanVertices A).card

def cleanVertexContribution (weight x d : ℤ) : ℤ :=
  if x = 0 ∧ d = 0 then weight else 0

private theorem sum_cleanVertexContribution (A : V → V → ℤ) (weight : ℤ) :
    (∑ i, cleanVertexContribution weight (dev A i) (rowDeficit A i)) =
      weight * (cleanVertexCount A : ℤ) := by
  simp only [cleanVertexContribution, cleanVertexCount, cleanVertices, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- The clean bound contributes to the vertex column, whose original score is doubled. -/
def cleanCertificateVertexScore (p : Profile) (types : Finset NeighborKind)
    (w : TriangleVertexWeights) (weight x : ℤ) (s : TriangleVertexState) : ℤ :=
  certificateVertexScore p types w x s + 2 * cleanVertexContribution weight x s.deficit

private theorem cleanCertificateVertexScore_actual {A : V → V → ℤ} (h : Avoiding A)
    (types : Finset NeighborKind) (w : TriangleVertexWeights) (weight : ℤ) (i : V)
    (covered : ∀ j ∈ (Finset.univ : Finset V).erase i, vertexNeighborKind A i j ∈ types) :
    cleanCertificateVertexScore (profileOf A) types w weight (dev A i) (actualTriangleVertexState A i) =
      vertexChargeScore (fun j => w.base (dev A j) + cleanVertexContribution weight (dev A j) (rowDeficit A j))
        (oddRedCorrection A w) (certificateEndpointAt A w.endpoint) (certificateWedgeAt A w.wedge) i := by
  rw [cleanCertificateVertexScore, certificateVertexScore_actual h types w i covered]
  unfold vertexChargeScore certificateEndpointAt certificateWedgeAt vertexNeighborKind actualTriangleVertexState
  ring

def cleanCertificateVerticesNonnegative (p : Profile) (states : ℤ → List TriangleVertexState)
    (w : TriangleVertexWeights) (weight : ℤ) : Bool :=
  (certificatePopulatedDeviations p).all fun x => (states x).all fun s =>
    decide (0 ≤ w.oddRed x s.deficit ∧
      0 ≤ cleanCertificateVertexScore p (triangleCertificateKinds p) w weight x s)

structure CleanTriangleCertificate where
  rounds : ℕ
  cleanMax : ℕ
  cleanWeight : ℤ
  certificate : TriangleIntegerCertificate

def CleanTriangleCertificate.profile (c : CleanTriangleCertificate) : Profile :=
  c.certificate.profile

def cleanTriangleCertificateOK (prune : TriangleStatePruner) (c : CleanTriangleCertificate) : Bool :=
  let p := c.profile
  let w := c.certificate.vertexWeights
  let states := prune p c.rounds
  conditionalCandidateOK p && (decide (0 ≤ c.cleanWeight) &&
    (decide (profileTotal p w.base + c.cleanWeight * (c.cleanMax : ℤ) < 0) &&
    (cleanCertificateVerticesNonnegative p states w c.cleanWeight &&
    (certificatePairsNonnegative p (triangleStateRows states) w.endpoint c.certificate.pageWeights &&
      certificateTriplesNonnegative p w.wedge c.certificate.pageWeights))))

theorem cleanTriangleCertificate_check_parts (prune : TriangleStatePruner) (c : CleanTriangleCertificate)
    (hprofile : conditionalCandidateOK c.profile = true)
    (hweight : decide (0 ≤ c.cleanWeight) = true)
    (hbase : decide (profileTotal c.profile c.certificate.vertexWeights.base +
      c.cleanWeight * (c.cleanMax : ℤ) < 0) = true)
    (hvertices : cleanCertificateVerticesNonnegative c.profile (prune c.profile c.rounds)
      c.certificate.vertexWeights c.cleanWeight = true)
    (hpairs : certificatePairsNonnegative c.profile (triangleStateRows (prune c.profile c.rounds))
      c.certificate.vertexWeights.endpoint c.certificate.pageWeights = true)
    (htriples : certificateTriplesNonnegative c.profile c.certificate.vertexWeights.wedge
      c.certificate.pageWeights = true) : cleanTriangleCertificateOK prune c = true := by
  simp only [cleanTriangleCertificateOK, hprofile, hweight, hbase, hvertices, hpairs, htriples,
    Bool.and_self]

/-- A verified certificate closes its profile whenever the clean count is at most its bound. -/
theorem cleanTriangleCertificate_sound {A : V → V → ℤ} (h : Avoiding A)
    {prune : TriangleStatePruner}
    (hcovers : ∀ rounds, triangleStateTableCovers A (prune (profileOf A) rounds))
    {c : CleanTriangleCertificate} (hc : cleanTriangleCertificateOK prune c = true) :
    c.profile ∈ parityProfiles ∧ (profileOf A = c.profile → c.cleanMax < cleanVertexCount A) := by
  dsimp only [cleanTriangleCertificateOK] at hc
  obtain ⟨hprofile, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hweight, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hbase, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hvertices, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hpairs, htriples⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨conditionalCandidate_mem_parity hprofile, ?_⟩
  intro heq
  by_contra! hcount
  rw [← heq] at hbase hvertices hpairs htriples
  let w := c.certificate.vertexWeights
  let page := c.certificate.pageWeights
  let states := prune (profileOf A) c.rounds
  have hcov : triangleStateTableCovers A states := hcovers c.rounds
  have localChecks (i : V) := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hvertices _ (actual_deviation_populated h i)) _ (hcov i))
  have covered (i j : V) (_ : j ∈ (Finset.univ : Finset V).erase i) :
      vertexNeighborKind A i j ∈ triangleCertificateKinds (profileOf A) := by
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (actual_deviation_populated h j), Finset.mem_univ _⟩
  have hrows (i : V) : rowDeficit A i ∈ triangleStateRows states (dev A i) :=
    List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, hcov i, rfl⟩)
  apply triangle_charge_contradiction
    (fun i => w.base (dev A i) + cleanVertexContribution c.cleanWeight (dev A i) (rowDeficit A i))
    (oddRedCorrection A w) (certificateEndpointAt A w.endpoint) (certificateWedgeAt A w.wedge)
    (pageChargeAt A page)
  · intro i
    exact oddRedCorrection_nonpos h w i (localChecks i).1
  · intro i
    exact (cleanCertificateVertexScore_actual h _ w c.cleanWeight i (covered i)) ▸ (localChecks i).2
  · exact fun _ _ hne => certificatePairsNonnegative_sound h hrows hpairs hne
  · exact fun _ _ _ hne => certificateTriplesNonnegative_sound h htriples hne
  · rw [Finset.sum_add_distrib, ← sum_profileOf h w.base, sum_cleanVertexContribution]
    have hcountInt : (cleanVertexCount A : ℤ) ≤ (c.cleanMax : ℤ) := by exact_mod_cast hcount
    have hnonnegative : 0 ≤ c.cleanWeight := of_decide_eq_true hweight
    have hnegative : profileTotal (profileOf A) w.base + c.cleanWeight * (c.cleanMax : ℤ) < 0 :=
      of_decide_eq_true hbase
    exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left hcountInt hnonnegative) _) hnegative

#print axioms cleanTriangleCertificate_sound

end LeapsInBounds.Proofs.BookRamsey611
