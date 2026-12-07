module

public import LeapsInBounds.Proofs.BookRamsey611.TriangleVertexScore
public import LeapsInBounds.Proofs.BookRamsey611.TrianglePairTripleChecks

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

def triangleCertificateKinds (p : Profile) : Finset NeighborKind :=
  (certificatePopulatedDeviations p).toFinset.product Finset.univ

def certificateVerticesNonnegative (p : Profile) (states : ℤ → List TriangleVertexState)
    (w : TriangleVertexWeights) : Bool :=
  (certificatePopulatedDeviations p).all fun x => (states x).all fun s =>
    decide (0 ≤ w.oddRed x s.deficit ∧ 0 ≤ certificateVertexScore p (triangleCertificateKinds p) w x s)

/-- Sound assembly of the three exact column checks, with any covering state table. -/
theorem no_avoiding_of_triangle_certificate {A : V → V → ℤ} (h : Avoiding A)
    (states : ℤ → List TriangleVertexState) (w : TriangleVertexWeights) (page : PageWeights)
    (hcovers : triangleStateTableCovers A states)
    (hvertices : certificateVerticesNonnegative (profileOf A) states w = true)
    (hpairs : ∀ i j, i ≠ j → 0 ≤ pairChargeScore (certificateEndpointAt A w.endpoint) (pageChargeAt A page) i j)
    (htriples : ∀ i j k, distinctTriple i j k →
      0 ≤ tripleChargeScore (certificateWedgeAt A w.wedge) (pageChargeAt A page) i j k)
    (hbase : profileTotal (profileOf A) w.base < 0) : False := by
  have localChecks (i : V) := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp hvertices _ (actual_deviation_populated h i)) _ (hcovers i))
  have covered (i j : V) (_ : j ∈ (Finset.univ : Finset V).erase i) :
      vertexNeighborKind A i j ∈ triangleCertificateKinds (profileOf A) := by
    exact Finset.mem_product.mpr ⟨List.mem_toFinset.mpr (actual_deviation_populated h j), Finset.mem_univ _⟩
  apply triangle_charge_contradiction (fun i => w.base (dev A i)) (oddRedCorrection A w)
    (certificateEndpointAt A w.endpoint) (certificateWedgeAt A w.wedge) (pageChargeAt A page)
  · intro i
    exact oddRedCorrection_nonpos h w i (localChecks i).1
  · intro i
    have hv := (localChecks i).2
    rw [certificateVertexScore_actual h _ w i (covered i)] at hv
    exact hv
  · exact hpairs
  · exact htriples
  · exact (sum_profileOf h w.base) ▸ hbase

#print axioms no_avoiding_of_triangle_certificate

structure TriangleIntegerCertificate where
  histogram : List ℕ
  vertex : List (ℤ × ℤ)
  degree : List ((ℤ × ℤ × NeighborKind) × ℤ)
  deficit : List ((ℤ × ℤ) × ℤ)
  oddRed : List ((ℤ × ℤ) × ℤ)
  wedge : List ((ℤ × NeighborKind × NeighborKind) × ℤ)
  page : List ((ℤ × ℤ × Bool × Bool) × ℤ)

def TriangleIntegerCertificate.profile (c : TriangleIntegerCertificate) : Profile :=
  profileDeviations.zip c.histogram

def TriangleIntegerCertificate.vertexWeights (c : TriangleIntegerCertificate) : TriangleVertexWeights where
  base x := (c.vertex.lookup x).getD 0
  degree x d y := (c.degree.lookup (x, d, y)).getD 0
  deficit x d := (c.deficit.lookup (x, d)).getD 0
  oddRed x d := (c.oddRed.lookup (x, d)).getD 0
  wedge x u v :=
    let key := if u.1 < v.1 ∨ (u.1 = v.1 ∧ (!u.2 || v.2) = true) then (x, u, v) else (x, v, u)
    (c.wedge.lookup key).getD 0

def TriangleIntegerCertificate.pageWeights (c : TriangleIntegerCertificate) : PageWeights :=
  fun x y red color => (c.page.lookup (min x y, max x y, red, color)).getD 0

def triangleStateRows (states : ℤ → List TriangleVertexState) (x : ℤ) : List ℤ :=
  ((states x).map TriangleVertexState.deficit).eraseDups

def triangleIntegerCertificateOKWith (stateTable : Profile → ℤ → List TriangleVertexState)
    (c : TriangleIntegerCertificate) : Bool :=
  let p := c.profile
  let w := c.vertexWeights
  let states := stateTable p
  conditionalCandidateOK p && (decide (profileTotal p w.base < 0) &&
    (certificateVerticesNonnegative p states w &&
    (certificatePairsNonnegative p (triangleStateRows states) w.endpoint c.pageWeights &&
      certificateTriplesNonnegative p w.wedge c.pageWeights)))

def triangleIntegerCertificateOK (c : TriangleIntegerCertificate) : Bool :=
  triangleIntegerCertificateOKWith triangleVertexStates c

theorem triangleIntegerCertificate_check_parts_with (stateTable : Profile → ℤ → List TriangleVertexState)
    (c : TriangleIntegerCertificate)
    (hprofile : conditionalCandidateOK c.profile = true)
    (hbase : decide (profileTotal c.profile c.vertexWeights.base < 0) = true)
    (hvertices : certificateVerticesNonnegative c.profile (stateTable c.profile) c.vertexWeights = true)
    (hpairs : certificatePairsNonnegative c.profile (triangleStateRows (stateTable c.profile))
      c.vertexWeights.endpoint c.pageWeights = true)
    (htriples : certificateTriplesNonnegative c.profile c.vertexWeights.wedge c.pageWeights = true) :
    triangleIntegerCertificateOKWith stateTable c = true := by
  simp only [triangleIntegerCertificateOKWith, hprofile, hbase, hvertices, hpairs, htriples, Bool.and_self]

theorem triangleIntegerCertificate_check_parts (c : TriangleIntegerCertificate)
    (hprofile : conditionalCandidateOK c.profile = true)
    (hbase : decide (profileTotal c.profile c.vertexWeights.base < 0) = true)
    (hvertices : certificateVerticesNonnegative c.profile (triangleVertexStates c.profile) c.vertexWeights = true)
    (hpairs : certificatePairsNonnegative c.profile (triangleStateRows (triangleVertexStates c.profile))
      c.vertexWeights.endpoint c.pageWeights = true)
    (htriples : certificateTriplesNonnegative c.profile c.vertexWeights.wedge c.pageWeights = true) :
    triangleIntegerCertificateOK c = true :=
  triangleIntegerCertificate_check_parts_with triangleVertexStates c hprofile hbase hvertices hpairs htriples

theorem triangleIntegerCertificate_sound_with {A : V → V → ℤ} (h : Avoiding A)
    {stateTable : Profile → ℤ → List TriangleVertexState}
    (hcov : triangleStateTableCovers A (stateTable (profileOf A)))
    {c : TriangleIntegerCertificate} (hc : triangleIntegerCertificateOKWith stateTable c = true) :
    c.profile ∈ parityProfiles ∧ profileOf A ≠ c.profile := by
  dsimp only [triangleIntegerCertificateOKWith] at hc
  obtain ⟨hprofile, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hbase, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hvertices, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hpairs, htriples⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨conditionalCandidate_mem_parity hprofile, ?_⟩
  intro heq
  rw [← heq] at hbase hvertices hpairs htriples
  have hrows (i : V) : rowDeficit A i ∈ triangleStateRows (stateTable (profileOf A)) (dev A i) := by
    exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨_, hcov i, rfl⟩)
  exact no_avoiding_of_triangle_certificate h _ _ _ hcov hvertices
    (fun _ _ hne => certificatePairsNonnegative_sound h hrows hpairs hne)
    (fun _ _ _ hne => certificateTriplesNonnegative_sound h htriples hne) (of_decide_eq_true hbase)

theorem triangleIntegerCertificate_sound {A : V → V → ℤ} (h : Avoiding A)
    {c : TriangleIntegerCertificate} (hc : triangleIntegerCertificateOK c = true) :
    c.profile ∈ parityProfiles ∧ profileOf A ≠ c.profile :=
  triangleIntegerCertificate_sound_with h (initialTriangleStateTableCovers h) hc

#print axioms triangleIntegerCertificate_sound

end LeapsInBounds.Proofs.BookRamsey611
