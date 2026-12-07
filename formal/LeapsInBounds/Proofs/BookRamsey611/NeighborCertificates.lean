module

public import LeapsInBounds.Proofs.BookRamsey611.NeighborBounds

@[expose] public section

/-!
# Certificates for the neighbor bounds

Each entry gives a histogram, an occupied degree class, and a threshold at
which the degree class has no possible row deficit.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

abbrev NeighborCertificate := List ℕ × ℤ × ℤ

def certificateProfile (c : NeighborCertificate) : Profile :=
  profileDeviations.zip c.1

def neighborCertificates : List NeighborCertificate := [
  ([0, 0, 0, 0, 0, 0, 0, 1, 0, 34], 4, 0),
  ([0, 0, 0, 0, 0, 0, 2, 0, 0, 33], 3, 0),
  ([0, 0, 0, 0, 0, 1, 0, 0, 0, 34], 2, 0),
  ([0, 0, 0, 0, 0, 1, 0, 1, 0, 33], 4, 0),
  ([0, 0, 0, 0, 0, 1, 2, 0, 0, 32], 3, 0),
  ([0, 0, 0, 0, 0, 2, 0, 0, 0, 33], 2, 0),
  ([0, 0, 0, 0, 0, 2, 0, 1, 0, 32], 4, 0),
  ([0, 0, 0, 0, 0, 2, 2, 0, 0, 31], 3, 0),
  ([0, 0, 0, 0, 1, 0, 1, 0, 0, 33], 3, 0),
  ([0, 0, 0, 0, 1, 1, 1, 0, 0, 32], 3, 0),
  ([0, 0, 0, 0, 1, 2, 1, 0, 0, 31], 3, 0),
  ([0, 0, 0, 0, 1, 3, 1, 0, 0, 30], 3, 0),
  ([0, 0, 0, 0, 1, 4, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 0, 2, 0, 0, 1, 0, 32], 4, 0),
  ([0, 0, 0, 0, 2, 0, 2, 0, 0, 31], 3, 0),
  ([0, 0, 0, 0, 2, 1, 0, 0, 0, 32], 2, 0),
  ([0, 0, 0, 0, 2, 1, 0, 1, 0, 31], 4, 0),
  ([0, 0, 0, 0, 2, 1, 2, 0, 0, 30], 3, 0),
  ([0, 0, 0, 0, 2, 2, 0, 1, 0, 30], 4, 0),
  ([0, 0, 0, 0, 3, 0, 1, 0, 0, 31], 3, 0),
  ([0, 0, 0, 0, 3, 1, 1, 0, 0, 30], 3, 0),
  ([0, 0, 0, 0, 3, 2, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 0, 3, 3, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 0, 4, 0, 0, 1, 0, 30], 4, 0),
  ([0, 0, 0, 0, 4, 0, 2, 0, 0, 29], 3, 0),
  ([0, 0, 0, 0, 4, 1, 0, 1, 0, 29], 4, 0),
  ([0, 0, 0, 0, 5, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 0, 5, 1, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 0, 5, 2, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 0, 6, 0, 0, 1, 0, 28], 4, 0),
  ([0, 0, 0, 0, 6, 0, 2, 0, 0, 27], 3, 0),
  ([0, 0, 0, 0, 7, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 0, 7, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 0, 8, 0, 0, 1, 0, 26], 4, 0),
  ([0, 0, 0, 0, 9, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 1, 0, 0, 1, 0, 0, 33], 3, 0),
  ([0, 0, 0, 1, 0, 1, 1, 0, 0, 32], 3, 0),
  ([0, 0, 0, 1, 0, 2, 1, 0, 0, 31], 3, 0),
  ([0, 0, 0, 1, 0, 3, 1, 0, 0, 30], 3, 0),
  ([0, 0, 0, 1, 0, 4, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 1, 1, 0, 0, 1, 0, 32], 4, 0),
  ([0, 0, 0, 1, 1, 0, 2, 0, 0, 31], 3, 0),
  ([0, 0, 0, 1, 1, 1, 0, 0, 0, 32], 2, 0),
  ([0, 0, 0, 1, 1, 1, 0, 1, 0, 31], 4, 0),
  ([0, 0, 0, 1, 1, 1, 2, 0, 0, 30], 3, 0),
  ([0, 0, 0, 1, 2, 0, 1, 0, 0, 31], 3, 0),
  ([0, 0, 0, 1, 2, 1, 1, 0, 0, 30], 3, 0),
  ([0, 0, 0, 1, 2, 2, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 1, 2, 3, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 1, 3, 0, 0, 1, 0, 30], 4, 0),
  ([0, 0, 0, 1, 3, 0, 2, 0, 0, 29], 3, 0),
  ([0, 0, 0, 1, 3, 1, 0, 1, 0, 29], 4, 0),
  ([0, 0, 0, 1, 4, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 1, 4, 1, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 1, 4, 2, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 1, 5, 0, 0, 1, 0, 28], 4, 0),
  ([0, 0, 0, 1, 5, 0, 2, 0, 0, 27], 3, 0),
  ([0, 0, 0, 1, 6, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 1, 6, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 1, 7, 0, 0, 1, 0, 26], 4, 0),
  ([0, 0, 0, 1, 8, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 2, 0, 0, 0, 1, 0, 32], 4, 0),
  ([0, 0, 0, 2, 0, 0, 2, 0, 0, 31], 3, 0),
  ([0, 0, 0, 2, 0, 1, 0, 0, 0, 32], 2, 0),
  ([0, 0, 0, 2, 0, 1, 0, 1, 0, 31], 4, 0),
  ([0, 0, 0, 2, 0, 1, 2, 0, 0, 30], 3, 0),
  ([0, 0, 0, 2, 1, 0, 1, 0, 0, 31], 3, 0),
  ([0, 0, 0, 2, 1, 1, 1, 0, 0, 30], 3, 0),
  ([0, 0, 0, 2, 1, 2, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 2, 1, 3, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 2, 2, 0, 0, 1, 0, 30], 4, 0),
  ([0, 0, 0, 2, 2, 0, 2, 0, 0, 29], 3, 0),
  ([0, 0, 0, 2, 2, 1, 0, 1, 0, 29], 4, 0),
  ([0, 0, 0, 2, 3, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 2, 3, 1, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 2, 3, 2, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 2, 4, 0, 0, 1, 0, 28], 4, 0),
  ([0, 0, 0, 2, 5, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 2, 5, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 2, 7, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 3, 0, 0, 1, 0, 0, 31], 3, 0),
  ([0, 0, 0, 3, 0, 1, 1, 0, 0, 30], 3, 0),
  ([0, 0, 0, 3, 0, 2, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 3, 0, 3, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 3, 1, 0, 0, 1, 0, 30], 4, 0),
  ([0, 0, 0, 3, 1, 0, 2, 0, 0, 29], 3, 0),
  ([0, 0, 0, 3, 2, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 3, 2, 1, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 3, 2, 2, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 3, 3, 0, 0, 1, 0, 28], 4, 0),
  ([0, 0, 0, 3, 4, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 3, 4, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 3, 6, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 4, 0, 0, 0, 1, 0, 30], 4, 0),
  ([0, 0, 0, 4, 0, 0, 2, 0, 0, 29], 3, 0),
  ([0, 0, 0, 4, 1, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 4, 1, 1, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 4, 1, 2, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 4, 2, 0, 0, 1, 0, 28], 4, 0),
  ([0, 0, 0, 4, 3, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 4, 3, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 4, 5, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 5, 0, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 0, 5, 0, 1, 1, 0, 0, 28], 3, 0),
  ([0, 0, 0, 5, 0, 2, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 5, 2, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 5, 2, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 5, 4, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 6, 1, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 6, 1, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 6, 3, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 7, 0, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 0, 7, 0, 1, 1, 0, 0, 26], 3, 0),
  ([0, 0, 0, 7, 2, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 8, 1, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 0, 9, 0, 0, 1, 0, 0, 25], 3, 0),
  ([0, 0, 1, 0, 0, 0, 0, 1, 0, 33], 4, 0),
  ([0, 0, 1, 0, 0, 0, 2, 0, 0, 32], 3, 0),
  ([0, 0, 1, 0, 0, 1, 0, 0, 0, 33], 2, 0),
  ([0, 0, 1, 0, 0, 1, 0, 1, 0, 32], 4, 0),
  ([0, 0, 1, 0, 1, 0, 1, 0, 0, 32], 3, 0),
  ([0, 0, 1, 0, 1, 1, 1, 0, 0, 31], 3, 0),
  ([0, 0, 1, 0, 1, 2, 1, 0, 0, 30], 3, 0),
  ([0, 0, 1, 0, 2, 0, 0, 1, 0, 31], 4, 0),
  ([0, 0, 1, 0, 2, 0, 2, 0, 0, 30], 3, 0),
  ([0, 0, 1, 0, 3, 0, 1, 0, 0, 30], 3, 0),
  ([0, 0, 1, 0, 3, 1, 1, 0, 0, 29], 3, 0),
  ([0, 0, 1, 0, 3, 2, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 0, 4, 0, 0, 1, 0, 29], 4, 0),
  ([0, 0, 1, 0, 5, 0, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 0, 5, 1, 1, 0, 0, 27], 3, 0),
  ([0, 0, 1, 0, 7, 0, 1, 0, 0, 26], 3, 0),
  ([0, 0, 1, 1, 0, 0, 1, 0, 0, 32], 3, 0),
  ([0, 0, 1, 1, 0, 1, 1, 0, 0, 31], 3, 0),
  ([0, 0, 1, 1, 0, 2, 1, 0, 0, 30], 3, 0),
  ([0, 0, 1, 1, 1, 0, 0, 1, 0, 31], 4, 0),
  ([0, 0, 1, 1, 2, 0, 1, 0, 0, 30], 3, 0),
  ([0, 0, 1, 1, 2, 1, 1, 0, 0, 29], 3, 0),
  ([0, 0, 1, 1, 2, 2, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 1, 4, 0, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 1, 4, 1, 1, 0, 0, 27], 3, 0),
  ([0, 0, 1, 1, 6, 0, 1, 0, 0, 26], 3, 0),
  ([0, 0, 1, 2, 0, 0, 0, 1, 0, 31], 4, 0),
  ([0, 0, 1, 2, 1, 0, 1, 0, 0, 30], 3, 0),
  ([0, 0, 1, 2, 1, 1, 1, 0, 0, 29], 3, 0),
  ([0, 0, 1, 2, 3, 0, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 2, 3, 1, 1, 0, 0, 27], 3, 0),
  ([0, 0, 1, 2, 5, 0, 1, 0, 0, 26], 3, 0),
  ([0, 0, 1, 3, 0, 0, 1, 0, 0, 30], 3, 0),
  ([0, 0, 1, 3, 0, 1, 1, 0, 0, 29], 3, 0),
  ([0, 0, 1, 3, 2, 0, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 3, 2, 1, 1, 0, 0, 27], 3, 0),
  ([0, 0, 1, 3, 4, 0, 1, 0, 0, 26], 3, 0),
  ([0, 0, 1, 4, 1, 0, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 4, 3, 0, 1, 0, 0, 26], 3, 0),
  ([0, 0, 1, 5, 0, 0, 1, 0, 0, 28], 3, 0),
  ([0, 0, 1, 5, 2, 0, 1, 0, 0, 26], 3, 0),
  ([0, 0, 2, 0, 1, 0, 1, 0, 0, 31], 3, 0),
  ([0, 0, 2, 0, 1, 1, 1, 0, 0, 30], 3, 0),
  ([0, 0, 2, 0, 3, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 2, 0, 5, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 2, 1, 0, 0, 1, 0, 0, 31], 3, 0),
  ([0, 0, 2, 1, 0, 1, 1, 0, 0, 30], 3, 0),
  ([0, 0, 2, 1, 2, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 2, 1, 4, 0, 1, 0, 0, 27], 3, 0),
  ([0, 0, 2, 2, 1, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 2, 3, 0, 0, 1, 0, 0, 29], 3, 0),
  ([0, 0, 3, 0, 1, 0, 1, 0, 0, 30], 3, 0),
  ([0, 1, 0, 0, 0, 0, 1, 0, 0, 33], -3, 0),
  ([0, 1, 0, 0, 0, 1, 1, 0, 0, 32], 3, 0),
  ([0, 1, 0, 0, 1, 0, 0, 0, 0, 33], -3, 0),
  ([0, 1, 0, 0, 1, 1, 0, 0, 0, 32], -3, 0),
  ([0, 1, 0, 0, 2, 0, 1, 0, 0, 31], 3, 0),
  ([0, 1, 0, 0, 3, 0, 0, 0, 0, 31], -3, 0),
  ([0, 1, 0, 0, 4, 0, 1, 0, 0, 29], 3, 0),
  ([0, 1, 0, 1, 0, 0, 0, 0, 0, 33], -3, 0),
  ([0, 1, 0, 1, 0, 1, 0, 0, 0, 32], -3, 0),
  ([0, 1, 0, 1, 1, 0, 1, 0, 0, 31], 3, 0),
  ([0, 1, 0, 1, 2, 0, 0, 0, 0, 31], -3, 0),
  ([0, 1, 0, 1, 3, 0, 1, 0, 0, 29], 3, 0),
  ([0, 1, 0, 2, 0, 0, 1, 0, 0, 31], 3, 0),
  ([0, 1, 0, 2, 1, 0, 0, 0, 0, 31], -3, 0),
  ([0, 1, 0, 3, 0, 0, 0, 0, 0, 31], -3, 0),
  ([0, 1, 1, 0, 0, 0, 1, 0, 0, 32], 3, 0),
  ([0, 1, 1, 0, 1, 0, 0, 0, 0, 32], -3, 0),
  ([0, 1, 1, 1, 0, 0, 0, 0, 0, 32], -3, 0),
  ([0, 2, 0, 0, 0, 0, 0, 0, 0, 33], -3, 0),
  ([1, 0, 0, 0, 0, 0, 0, 0, 0, 34], -4, 0),
  ([1, 0, 0, 0, 0, 1, 0, 0, 0, 33], -4, 0),
  ([1, 0, 0, 0, 2, 0, 0, 0, 0, 32], -4, 0),
  ([1, 0, 0, 0, 2, 1, 0, 0, 0, 31], -4, 0),
  ([1, 0, 0, 0, 4, 0, 0, 0, 0, 30], -4, 0),
  ([1, 0, 0, 0, 6, 0, 0, 0, 0, 28], -4, 0),
  ([1, 0, 0, 1, 1, 0, 0, 0, 0, 32], -4, 0),
  ([1, 0, 0, 1, 1, 1, 0, 0, 0, 31], -4, 0),
  ([1, 0, 0, 1, 3, 0, 0, 0, 0, 30], -4, 0),
  ([1, 0, 0, 2, 0, 0, 0, 0, 0, 32], -4, 0),
  ([1, 0, 0, 2, 2, 0, 0, 0, 0, 30], -4, 0),
  ([1, 0, 0, 3, 1, 0, 0, 0, 0, 30], -4, 0),
  ([1, 0, 1, 0, 0, 0, 0, 0, 0, 33], -4, 0)
]

def certificateOK (c : NeighborCertificate) : Bool :=
  let p := certificateProfile c
  let (x, t) := c.2
  decide (p.map Prod.fst = profileDeviations ∧ (p.map Prod.snd).sum = 35 ∧
    profileTotal p deviationCost ≤ 70 ∧ profileTotal p id % 2 = 0 ∧
    profileOddCount p ≤ profileDeficitBudget p) &&
  ((p.any fun row => decide (row.1 = x ∧ 0 < row.2)) &&
    (profileDeviations.contains t && !(neighborWindowOK p x t)))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem neighborCertificates_checked : neighborCertificates.all certificateOK = true := by
  decide +kernel

theorem certificate_in_neighborRejectedProfiles {c : NeighborCertificate}
    (hc : certificateOK c = true) : certificateProfile c ∈ neighborRejectedProfiles := by
  dsimp only [certificateOK] at hc
  obtain ⟨hinfo, hrest⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hwitness, hrest⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨ht, hbad⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hkeys, hn, hcost, heven, hparity⟩ := of_decide_eq_true hinfo
  have hinit := (mem_initialProfiles _).mpr ⟨hkeys, hn, hcost, heven⟩
  have hadmitted : certificateProfile c ∈ parityProfiles :=
    List.mem_filter.mpr ⟨hinit, decide_eq_true hparity⟩
  refine List.mem_filter.mpr ⟨hadmitted, ?_⟩
  cases hp : passesNeighborBounds (certificateProfile c)
  · rfl
  · obtain ⟨⟨x, n⟩, hrow, hchoice⟩ := List.any_eq_true.mp hwitness
    obtain ⟨he, hn⟩ := of_decide_eq_true hchoice
    change x = c.2.1 at he
    change 0 < n at hn
    have hrows := List.all_eq_true.mp hp _ hrow
    change (n == 0 || profileDeviations.all (neighborWindowOK (certificateProfile c) x)) = true at hrows
    have hne : (n == 0) = false := by simp [Nat.ne_of_gt hn]
    rw [hne, Bool.false_or, he] at hrows
    have hgood := List.all_eq_true.mp hrows _ (List.contains_iff_mem.mp ht)
    simp [hgood] at hbad

def certifiedNeighborProfiles : List Profile :=
  neighborCertificates.map certificateProfile

theorem certifiedNeighborProfiles_count : certifiedNeighborProfiles.length = 200 := by
  decide +kernel

def profileKey (p : Profile) : ℕ := p.foldl (fun key row => 36 * key + row.2) 0

set_option maxRecDepth 20000 in
theorem certifiedNeighborProfiles_nodup : certifiedNeighborProfiles.Nodup := by
  have h : (certifiedNeighborProfiles.map profileKey).IsChain (· < ·) := by decide +kernel
  rw [List.isChain_iff_pairwise] at h
  exact List.Nodup.of_map _ (h.imp fun hlt => ne_of_lt hlt)

theorem certifiedNeighborProfiles_rejected {p : Profile} (hp : p ∈ certifiedNeighborProfiles) :
    p ∈ neighborRejectedProfiles := by
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hp
  exact certificate_in_neighborRejectedProfiles (List.all_eq_true.mp neighborCertificates_checked c hc)

theorem neighbor_profile_count_le : neighborProfiles.length ≤ 665 := by
  have hd : Disjoint neighborProfiles.toFinset certifiedNeighborProfiles.toFinset := by
    refine Finset.disjoint_left.mpr fun p hp hc => ?_
    have he := (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
    have hf := (List.mem_filter.mp (certifiedNeighborProfiles_rejected (List.mem_toFinset.mp hc))).2
    change passesNeighborBounds p = true at he
    change (!(passesNeighborBounds p)) = true at hf
    simp [he] at hf
  have hs : neighborProfiles.toFinset ∪ certifiedNeighborProfiles.toFinset ⊆ parityProfiles.toFinset := by
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
    · exact List.mem_toFinset.mpr
        (List.mem_filter.mp (certifiedNeighborProfiles_rejected (List.mem_toFinset.mp hp))).1
  have hl := Finset.card_le_card hs
  have hn : parityProfiles.Nodup := initialProfiles_nodup.filter _
  have hm : neighborProfiles.Nodup := hn.filter _
  rw [Finset.card_union_of_disjoint hd, List.toFinset_card_of_nodup hn,
    List.toFinset_card_of_nodup hm, List.toFinset_card_of_nodup certifiedNeighborProfiles_nodup,
    parity_profile_count, certifiedNeighborProfiles_count] at hl
  omega

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.neighborCertificates_checked
#print axioms LeapsInBounds.Proofs.BookRamsey611.neighbor_profile_count_le
