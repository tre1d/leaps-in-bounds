module

public import LeapsInBounds.Proofs.BookRamsey611.CleanAmbientTraceBound
public import LeapsInBounds.Proofs.BookRamsey611.CleanSpectralObstructionBlock
public import LeapsInBounds.Proofs.BookRamsey611.RemainingBookRamsey611Profiles

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

theorem checked_clean_profile_excluded {A : V → V → ℤ} (h : Avoiding A)
    {c : CleanTriangleCertificate} (hc : c ∈ cleanTriangleCertificateBatches.flatten) :
    profileOf A ≠ c.profile := by
  intro hp
  have hcount := checked_clean_triangle_certificate h hc hp
  have hshape := (clean_trace_comparison h hc hp).1
  apply clean_profile_excluded_of_eigenspace_bound h hc hp
  rcases hshape with h11 | h13
  · have hdim := cleanSquareEigenspace_finrank_of_eleven h (by omega)
    simp only [cleanEigenspaceLowerBound, h11, ite_true]
    exact_mod_cast hdim
  · have hdim := cleanSquareEigenspace_finrank_of_thirteen h (by omega)
    simp only [cleanEigenspaceLowerBound, h13, show (12 : ℕ) ≠ 10 by decide, ite_false]
    exact_mod_cast hdim

theorem avoiding_profile_eq_ramsey611_regular {A : V → V → ℤ} (h : Avoiding A) :
    profileOf A = regularRamsey611Profile := by
  have hp := avoiding_profile_mem_ramsey611_residual h
  rcases List.mem_append.mp hp with hc | hr
  · obtain ⟨c, hmem, hprofile⟩ := List.mem_map.mp hc
    exact (checked_clean_profile_excluded h hmem hprofile.symm).elim
  · exact List.mem_singleton.mp hr

theorem avoiding_deviation_eq_zero {A : V → V → ℤ} (h : Avoiding A) (i : V) : dev A i = 0 :=
  regular_deviation_of_profile h (avoiding_profile_eq_ramsey611_regular h) i

#print axioms checked_clean_profile_excluded
#print axioms avoiding_deviation_eq_zero

end LeapsInBounds.Proofs.BookRamsey611
