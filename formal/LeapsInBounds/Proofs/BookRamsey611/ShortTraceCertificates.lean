module

public import LeapsInBounds.Proofs.BookRamsey611.TraceChecks
public import LeapsInBounds.Proofs.BookRamsey611.ConditionalDegree

@[expose] public section

/-!
# Certificates for short row-deficit traces

A trace starts from the parity bounds. Each step narrows one class after
checking every removed deficit, and the final interval is empty in a class
that the profile requires to be occupied.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

structure ShortTraceCertificate where
  histogram : List ℕ
  blockingClass : ℤ
  restrictions : List RowRestriction

def shortTraceProfile (c : ShortTraceCertificate) : Profile :=
  profileDeviations.zip c.histogram

def shortTraceOKWith (rule : RowPairRule) (c : ShortTraceCertificate) : Bool :=
  let p := shortTraceProfile c
  let b := initialRowBounds p
  let last := traceBounds b c.restrictions c.blockingClass
  conditionalCandidateOK p && (hasOccupiedBin p c.blockingClass &&
    (checkTrace rule p b c.restrictions && decide (last.2 < last.1)))

def shortTraceOK := shortTraceOKWith ordinaryPairRule

theorem shortTrace_sound_with {A : V → V → ℤ} (h : Avoiding A) (rule : RowPairRule)
    {c : ShortTraceCertificate} (hc : shortTraceOKWith rule c = true) :
    shortTraceProfile c ∈ parityProfiles ∧ profileOf A ≠ shortTraceProfile c := by
  dsimp only [shortTraceOKWith] at hc
  obtain ⟨hprofile, hrest⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hoccupied, hrest⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨htrace, hempty⟩ := Bool.and_eq_true_iff.mp hrest
  refine ⟨conditionalCandidate_mem_parity hprofile, ?_⟩
  intro heq
  obtain ⟨n, hbin, hn⟩ := exists_occupied_bin hoccupied
  rw [← heq] at hbin htrace hempty
  obtain ⟨i, hi⟩ := positive_profile_bin_occurs hbin hn
  have hr := trace_preserves rule h _ c.restrictions (initialRowBounds_actual h) htrace i
  rw [hi] at hr
  exact not_lt_of_ge (hr.1.trans hr.2) (of_decide_eq_true hempty)

theorem checked_trace_batch_sound_with {A : V → V → ℤ} (h : Avoiding A) (rule : RowPairRule)
    (cs : List ShortTraceCertificate) (hc : cs.all (shortTraceOKWith rule) = true)
    {p : Profile} (hp : p ∈ cs.map shortTraceProfile) :
    p ∈ parityProfiles ∧ profileOf A ≠ p := by
  obtain ⟨c, hmem, rfl⟩ := List.mem_map.mp hp
  exact shortTrace_sound_with h rule (List.all_eq_true.mp hc _ hmem)

theorem checked_trace_batch_sound {A : V → V → ℤ} (h : Avoiding A)
    (cs : List ShortTraceCertificate) (hc : cs.all shortTraceOK = true)
    {p : Profile} (hp : p ∈ cs.map shortTraceProfile) :
    p ∈ parityProfiles ∧ profileOf A ≠ p :=
  checked_trace_batch_sound_with h ordinaryPairRule cs hc hp

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.shortTrace_sound_with
