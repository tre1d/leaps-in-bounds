module

public import LeapsInBounds.Proofs.BookRamsey611.ConditionalDegree

@[expose] public section

/-!
# Certificates with neither color possible for a pair of occupied classes
-/

namespace LeapsInBounds.Proofs.BookRamsey611

abbrev ConditionalPairCertificate := List ℕ × ℤ × ℤ

def conditionalPairProfile (c : ConditionalPairCertificate) : Profile :=
  profileDeviations.zip c.1

def conditionalPairCertificates : List ConditionalPairCertificate := [
  ([0, 0, 0, 0, 9, 1, 1, 0, 0, 24], 0, 3),
  ([0, 0, 0, 1, 1, 0, 0, 0, 0, 33], -1, 1),
  ([0, 0, 0, 1, 1, 2, 0, 0, 0, 31], -1, 2),
  ([0, 0, 0, 1, 3, 1, 0, 0, 0, 30], -1, 2),
  ([0, 0, 0, 1, 8, 1, 1, 0, 0, 24], -1, 3),
  ([0, 0, 0, 1, 10, 0, 1, 0, 0, 23], -1, 3),
  ([0, 0, 0, 2, 0, 2, 0, 0, 0, 31], -1, 2),
  ([0, 0, 0, 2, 2, 1, 0, 0, 0, 30], -1, 2),
  ([0, 0, 0, 2, 9, 0, 1, 0, 0, 23], -1, 3),
  ([0, 0, 0, 3, 1, 1, 0, 0, 0, 30], -1, 2),
  ([0, 0, 0, 3, 8, 0, 1, 0, 0, 23], -1, 3),
  ([0, 0, 0, 4, 0, 1, 0, 0, 0, 30], -1, 2),
  ([0, 0, 1, 0, 0, 2, 0, 0, 0, 32], -2, 2),
  ([0, 0, 1, 0, 0, 3, 0, 0, 0, 31], -2, 2),
  ([0, 0, 1, 0, 2, 0, 0, 0, 0, 32], -2, 1),
  ([0, 0, 1, 0, 2, 1, 0, 0, 0, 31], -2, 2),
  ([0, 0, 1, 0, 2, 2, 0, 0, 0, 30], -2, 2),
  ([0, 0, 1, 0, 4, 1, 0, 0, 0, 29], -2, 2),
  ([0, 0, 1, 1, 1, 0, 0, 0, 0, 32], -2, 1),
  ([0, 0, 1, 1, 1, 1, 0, 0, 0, 31], -2, 2),
  ([0, 0, 1, 1, 1, 2, 0, 0, 0, 30], -2, 2),
  ([0, 0, 1, 1, 3, 1, 0, 0, 0, 29], -2, 2),
  ([0, 0, 1, 2, 0, 1, 0, 0, 0, 31], -2, 2),
  ([0, 0, 1, 2, 0, 2, 0, 0, 0, 30], -2, 2),
  ([0, 0, 1, 2, 2, 1, 0, 0, 0, 29], -2, 2),
  ([0, 0, 1, 3, 1, 1, 0, 0, 0, 29], -2, 2),
  ([0, 0, 1, 4, 0, 1, 0, 0, 0, 29], -2, 2),
  ([0, 0, 2, 0, 0, 1, 0, 0, 0, 32], -2, 2),
  ([0, 0, 2, 0, 0, 2, 0, 0, 0, 31], -2, 2),
  ([0, 0, 2, 0, 2, 1, 0, 0, 0, 30], -2, 2),
  ([0, 0, 2, 1, 1, 1, 0, 0, 0, 30], -2, 2),
  ([0, 0, 2, 2, 0, 1, 0, 0, 0, 30], -2, 2),
  ([0, 0, 3, 0, 0, 1, 0, 0, 0, 31], -2, 2),
  ([0, 0, 4, 0, 0, 1, 0, 0, 0, 30], -2, 2),
  ([0, 1, 0, 0, 1, 2, 0, 0, 0, 31], -3, 2),
  ([0, 1, 0, 0, 1, 3, 0, 0, 0, 30], -3, 2),
  ([0, 1, 0, 0, 3, 1, 0, 0, 0, 30], -3, 2),
  ([0, 1, 0, 0, 3, 2, 0, 0, 0, 29], -3, 2),
  ([0, 1, 0, 0, 5, 1, 0, 0, 0, 28], -3, 2),
  ([0, 1, 0, 1, 0, 2, 0, 0, 0, 31], -3, 2),
  ([0, 1, 0, 1, 0, 3, 0, 0, 0, 30], -3, 2),
  ([0, 1, 0, 1, 2, 1, 0, 0, 0, 30], -3, 2),
  ([0, 1, 0, 1, 2, 2, 0, 0, 0, 29], -3, 2),
  ([0, 1, 0, 1, 4, 1, 0, 0, 0, 28], -3, 2),
  ([0, 1, 0, 2, 1, 1, 0, 0, 0, 30], -3, 2),
  ([0, 1, 0, 2, 1, 2, 0, 0, 0, 29], -3, 2),
  ([0, 1, 0, 2, 3, 1, 0, 0, 0, 28], -3, 2),
  ([0, 1, 0, 3, 0, 1, 0, 0, 0, 30], -3, 2),
  ([0, 1, 0, 3, 0, 2, 0, 0, 0, 29], -3, 2),
  ([0, 1, 0, 3, 2, 1, 0, 0, 0, 28], -3, 2),
  ([0, 1, 0, 4, 1, 1, 0, 0, 0, 28], -3, 2),
  ([0, 1, 0, 5, 0, 1, 0, 0, 0, 28], -3, 2),
  ([0, 1, 1, 0, 1, 1, 0, 0, 0, 31], -3, 2),
  ([0, 1, 1, 0, 3, 1, 0, 0, 0, 29], -3, 2),
  ([0, 1, 1, 1, 0, 1, 0, 0, 0, 31], -3, 2),
  ([0, 1, 1, 1, 2, 1, 0, 0, 0, 29], -3, 2)
]

def conditionalPairCertificateOK (c : ConditionalPairCertificate) : Bool :=
  let p := conditionalPairProfile c
  let (x,y) := c.2
  conditionalCandidateOK p && (hasOccupiedBin p x && (hasOccupiedBin p y &&
    (decide (x ≠ y) && (!conditionalColorOK p x y false && !conditionalColorOK p x y true))))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem conditionalPairCertificates_checked :
    conditionalPairCertificates.all conditionalPairCertificateOK = true := by
  decide +kernel

theorem conditionalPair_certificate_excludes {A : V → V → ℤ} (h : Avoiding A)
    {c : ConditionalPairCertificate} (hc : conditionalPairCertificateOK c = true) :
    conditionalPairProfile c ∈ parityProfiles ∧ profileOf A ≠ conditionalPairProfile c := by
  dsimp only [conditionalPairCertificateOK] at hc
  obtain ⟨hvalid, hc⟩ := Bool.and_eq_true_iff.mp hc
  refine ⟨conditionalCandidate_mem_parity hvalid, ?_⟩
  intro he
  obtain ⟨hx, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hy, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hne, hc⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hr⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨n, hnm, hn⟩ := exists_occupied_bin hx
  obtain ⟨m, hmm, hm⟩ := exists_occupied_bin hy
  rw [← he] at hnm hmm hb hr
  rcases occupied_pair_has_color h hnm hmm hn hm (of_decide_eq_true hne) with hblue | hred
  · simp [hblue] at hb
  · simp [hred] at hr

def conditionalPairExcludedProfiles : List Profile :=
  conditionalPairCertificates.map conditionalPairProfile

theorem conditionalPairExcludedProfiles_count : conditionalPairExcludedProfiles.length = 56 := by
  decide +kernel

theorem conditionalPair_profile_excluded {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ conditionalPairExcludedProfiles) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact conditionalPair_certificate_excludes h (List.all_eq_true.mp conditionalPairCertificates_checked c hc)

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.conditionalPairCertificates_checked
#print axioms LeapsInBounds.Proofs.BookRamsey611.conditionalPair_profile_excluded
