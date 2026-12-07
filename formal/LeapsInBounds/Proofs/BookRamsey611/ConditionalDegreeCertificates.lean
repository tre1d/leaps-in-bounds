module

public import LeapsInBounds.Proofs.BookRamsey611.ConditionalDegree

@[expose] public section

/-!
# Certificates with too many forced neighbors of one color
-/

namespace LeapsInBounds.Proofs.BookRamsey611

abbrev ConditionalDegreeCertificate := List ℕ × ℤ × Bool × List ℤ

def conditionalDegreeProfile (c : ConditionalDegreeCertificate) : Profile :=
  profileDeviations.zip c.1

def conditionalDegreeCertificates : List ConditionalDegreeCertificate := [
  ([0, 0, 0, 0, 0, 3, 0, 0, 0, 32], 2, true, [0]),
  ([0, 0, 0, 0, 0, 4, 0, 0, 0, 31], 2, true, [0]),
  ([0, 0, 0, 0, 0, 6, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 0, 0, 2, 0, 0, 0, 0, 33], 1, true, [0]),
  ([0, 0, 0, 0, 2, 2, 0, 0, 0, 31], 2, true, [0]),
  ([0, 0, 0, 0, 2, 3, 0, 0, 0, 30], 2, true, [0]),
  ([0, 0, 0, 0, 2, 6, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 0, 0, 4, 1, 0, 0, 0, 30], 2, true, [0]),
  ([0, 0, 0, 0, 4, 2, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 0, 0, 4, 5, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 0, 0, 6, 1, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 0, 8, 4, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 0, 0, 10, 3, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 0, 11, 0, 1, 0, 0, 23], 3, true, [0]),
  ([0, 0, 0, 0, 12, 3, 0, 0, 0, 20], 2, true, [0]),
  ([0, 0, 0, 0, 13, 0, 1, 0, 0, 21], 3, true, [0]),
  ([0, 0, 0, 0, 14, 2, 0, 0, 0, 19], 2, true, [0]),
  ([0, 0, 0, 1, 1, 3, 0, 0, 0, 30], 2, true, [0]),
  ([0, 0, 0, 1, 3, 2, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 0, 1, 3, 5, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 0, 1, 5, 1, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 1, 5, 4, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 0, 1, 7, 4, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 0, 1, 9, 3, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 1, 13, 2, 0, 0, 0, 19], 2, true, [0]),
  ([0, 0, 0, 1, 15, 1, 0, 0, 0, 18], 2, true, [0]),
  ([0, 0, 0, 1, 17, 1, 0, 0, 0, 16], 2, true, [1]),
  ([0, 0, 0, 1, 21, 0, 0, 0, 0, 13], -1, true, [1]),
  ([0, 0, 0, 2, 0, 3, 0, 0, 0, 30], 2, true, [0]),
  ([0, 0, 0, 2, 0, 5, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 2, 2, 2, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 0, 2, 2, 5, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 0, 2, 4, 1, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 2, 4, 4, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 0, 2, 8, 3, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 2, 10, 2, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 0, 2, 12, 2, 0, 0, 0, 19], 2, true, [0]),
  ([0, 0, 0, 2, 14, 1, 0, 0, 0, 18], 2, true, [0]),
  ([0, 0, 0, 3, 1, 2, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 0, 3, 3, 1, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 3, 3, 4, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 0, 3, 5, 3, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 0, 3, 7, 3, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 3, 9, 2, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 0, 3, 13, 1, 0, 0, 0, 18], 2, true, [0]),
  ([0, 0, 0, 4, 0, 2, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 0, 4, 0, 4, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 0, 4, 2, 1, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 4, 2, 4, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 0, 4, 4, 3, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 0, 4, 8, 2, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 0, 4, 10, 1, 0, 0, 0, 20], 2, true, [0]),
  ([0, 0, 0, 4, 12, 1, 0, 0, 0, 18], 2, true, [0]),
  ([0, 0, 0, 4, 16, 0, 0, 0, 0, 15], 1, true, [0, -1]),
  ([0, 0, 0, 5, 1, 1, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 5, 3, 3, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 0, 5, 5, 2, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 0, 5, 7, 2, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 0, 5, 9, 1, 0, 0, 0, 20], 2, true, [0]),
  ([0, 0, 0, 6, 0, 1, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 0, 6, 0, 3, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 0, 6, 2, 3, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 0, 6, 4, 2, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 0, 6, 8, 1, 0, 0, 0, 20], 2, true, [0]),
  ([0, 0, 0, 7, 3, 2, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 0, 7, 5, 1, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 7, 7, 1, 0, 0, 0, 20], 2, true, [0]),
  ([0, 0, 0, 7, 11, 0, 0, 0, 0, 17], 1, true, [0, -1]),
  ([0, 0, 0, 8, 0, 2, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 0, 8, 2, 2, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 0, 8, 4, 1, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 9, 3, 1, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 10, 0, 1, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 0, 10, 2, 1, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 0, 10, 6, 0, 0, 0, 0, 19], 1, true, [0]),
  ([0, 0, 0, 13, 1, 0, 0, 0, 0, 21], 1, true, [0]),
  ([0, 0, 0, 14, 0, 0, 0, 0, 0, 21], -1, true, [0]),
  ([0, 0, 1, 0, 0, 5, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 1, 0, 2, 4, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 1, 0, 4, 4, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 1, 0, 6, 3, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 1, 0, 10, 2, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 1, 0, 12, 1, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 1, 0, 14, 1, 0, 0, 0, 19], 2, true, [0]),
  ([0, 0, 1, 0, 18, 0, 0, 0, 0, 16], -2, true, [1, 0]),
  ([0, 0, 1, 1, 1, 4, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 1, 1, 5, 3, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 1, 1, 7, 2, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 1, 1, 9, 2, 0, 0, 0, 22], 2, true, [0]),
  ([0, 0, 1, 1, 11, 1, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 1, 2, 0, 4, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 1, 2, 2, 3, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 1, 2, 4, 3, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 1, 2, 6, 2, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 1, 2, 10, 1, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 1, 3, 1, 3, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 1, 3, 5, 2, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 1, 3, 7, 1, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 1, 3, 9, 1, 0, 0, 0, 21], 2, true, [0]),
  ([0, 0, 1, 3, 13, 0, 0, 0, 0, 18], -2, true, [0, 1]),
  ([0, 0, 1, 4, 0, 3, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 1, 4, 2, 2, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 1, 4, 4, 2, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 1, 4, 6, 1, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 1, 5, 1, 2, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 1, 5, 5, 1, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 1, 6, 0, 2, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 1, 6, 2, 1, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 1, 6, 4, 1, 0, 0, 0, 23], 2, true, [0]),
  ([0, 0, 1, 6, 8, 0, 0, 0, 0, 20], -2, true, [0, 1]),
  ([0, 0, 1, 7, 1, 1, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 1, 8, 0, 1, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 1, 9, 3, 0, 0, 0, 0, 22], -2, true, [0]),
  ([0, 0, 2, 0, 2, 3, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 2, 0, 4, 2, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 2, 0, 6, 2, 0, 0, 0, 25], 2, true, [0]),
  ([0, 0, 2, 0, 8, 1, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 2, 1, 1, 3, 0, 0, 0, 28], 2, true, [0]),
  ([0, 0, 2, 1, 3, 2, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 2, 1, 7, 1, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 2, 2, 2, 2, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 2, 2, 4, 1, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 2, 2, 6, 1, 0, 0, 0, 24], 2, true, [0]),
  ([0, 0, 2, 2, 10, 0, 0, 0, 0, 21], -2, true, [0]),
  ([0, 0, 2, 3, 1, 2, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 2, 3, 3, 1, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 2, 4, 2, 1, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 2, 5, 1, 1, 0, 0, 0, 26], 2, true, [0]),
  ([0, 0, 2, 5, 5, 0, 0, 0, 0, 23], -2, true, [0]),
  ([0, 0, 2, 8, 0, 0, 0, 0, 0, 25], -2, true, [0]),
  ([0, 0, 3, 0, 0, 2, 0, 0, 0, 30], 2, true, [0]),
  ([0, 0, 3, 0, 4, 1, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 3, 1, 1, 1, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 3, 1, 3, 1, 0, 0, 0, 27], 2, true, [0]),
  ([0, 0, 3, 1, 7, 0, 0, 0, 0, 24], -2, true, [0]),
  ([0, 0, 3, 2, 0, 1, 0, 0, 0, 29], 2, true, [0]),
  ([0, 0, 3, 4, 2, 0, 0, 0, 0, 26], -2, true, [0]),
  ([0, 0, 4, 0, 4, 0, 0, 0, 0, 27], -2, true, [0]),
  ([0, 0, 5, 0, 0, 0, 0, 0, 0, 30], -2, true, [0]),
  ([0, 1, 0, 0, 5, 2, 0, 0, 0, 27], 2, true, [0]),
  ([0, 1, 0, 0, 7, 1, 0, 0, 0, 26], 2, true, [0]),
  ([0, 1, 0, 1, 6, 1, 0, 0, 0, 26], 2, true, [0]),
  ([0, 1, 0, 2, 5, 1, 0, 0, 0, 26], 2, true, [0]),
  ([0, 1, 0, 2, 9, 0, 0, 0, 0, 23], 1, true, [0]),
  ([0, 1, 0, 5, 4, 0, 0, 0, 0, 25], 1, true, [0]),
  ([0, 1, 1, 1, 6, 0, 0, 0, 0, 26], -2, true, [0]),
  ([0, 1, 1, 4, 1, 0, 0, 0, 0, 28], -2, true, [0]),
  ([0, 1, 2, 0, 3, 0, 0, 0, 0, 29], -2, true, [0]),
  ([0, 2, 0, 0, 2, 0, 0, 0, 0, 31], 1, true, [0])
]

def conditionalDegreeCertificateOK (c : ConditionalDegreeCertificate) : Bool :=
  let p := conditionalDegreeProfile c
  let (x,red,ys) := c.2
  conditionalCandidateOK p && (hasOccupiedBin p x &&
    (decide (oppositeDegree x red < selectedDeviationCount p x ys) &&
      ys.all (fun y => !conditionalColorOK p x y red)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem conditionalDegreeCertificates_checked :
    conditionalDegreeCertificates.all conditionalDegreeCertificateOK = true := by
  decide +kernel

theorem conditionalDegree_certificate_excludes {A : V → V → ℤ} (h : Avoiding A)
    {c : ConditionalDegreeCertificate} (hc : conditionalDegreeCertificateOK c = true) :
    conditionalDegreeProfile c ∈ parityProfiles ∧ profileOf A ≠ conditionalDegreeProfile c := by
  dsimp only [conditionalDegreeCertificateOK] at hc
  obtain ⟨hvalid, hc⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨conditionalCandidate_mem_parity hvalid, ?_⟩
  intro he
  obtain ⟨hx, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hlarge, hnone⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨n, hnm, hn⟩ := exists_occupied_bin hx
  rw [← he] at hnm hnone
  obtain ⟨i, hi⟩ := positive_profile_bin_occurs hnm hn
  have hforbid (y : ℤ) (hy : y ∈ c.2.2.2) :
      conditionalColorOK (profileOf A) (dev A i) y c.2.2.1 = false := by
    rw [hi]
    have hbad := List.all_eq_true.mp hnone y hy
    simpa using hbad
  have hlimit := selected_count_le_opposite_degree h i c.2.2.2 c.2.2.1 hforbid
  rw [hi, he] at hlimit
  exact (not_lt_of_ge hlimit) (of_decide_eq_true hlarge)

def conditionalDegreeExcludedProfiles : List Profile :=
  conditionalDegreeCertificates.map conditionalDegreeProfile

theorem conditionalDegreeExcludedProfiles_count : conditionalDegreeExcludedProfiles.length = 149 := by
  decide +kernel

theorem conditionalDegree_profile_excluded {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ conditionalDegreeExcludedProfiles) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact conditionalDegree_certificate_excludes h (List.all_eq_true.mp conditionalDegreeCertificates_checked c hc)

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.conditionalDegreeCertificates_checked
#print axioms LeapsInBounds.Proofs.BookRamsey611.conditionalDegree_profile_excluded
