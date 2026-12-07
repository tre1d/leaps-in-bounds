module

public import LeapsInBounds.Proofs.BookRamsey611.ConditionalCertificateCounts

@[expose] public section

/-!
# A residue constraint on every row deficit

When all deviations lie in one residue class, a fixed-size neighbor set
inherits a residue for its weighted sum. This can raise the minimum deficit
above the minimum given by parity and an interval alone.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

theorem row_deficit_congruence (g y : ℤ) (hall : ∀ j, g ∣ dev A j - y) (i : V) :
    2 * g ∣ rowDeficit A i -
      (2 + devSum A - 2 * dev A i - (dev A i)^2 - 2 * deg A i * y) := by
  have hdvd : g ∣ ∑ j, A i j * (dev A j - y) :=
    Finset.dvd_sum (fun j _ => dvd_mul_of_dvd_right (hall j) (A i j))
  obtain ⟨k, hk⟩ := hdvd
  have heq : (∑ j, A i j * (dev A j - y)) = (∑ j, A i j * dev A j) - deg A i * y := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, deg]
  rw [heq] at hk
  refine ⟨-k, ?_⟩
  rw [dev_row_identity]
  linear_combination -2 * hk

def minusTwoProfile (n : ℕ) : Profile :=
  profileDeviations.map fun x => (x, if x = -2 then n else if x = 0 then 35 - n else 0)

theorem minusTwoProfile_excluded (h : Avoiding A) (n : ℕ) (hn : n = 2 ∨ n = 4) :
    profileOf A ≠ minusTwoProfile n := by
  intro hp
  have hmask : (minusTwoProfile n).all (fun entry =>
      decide (entry.2 = 0 ∨ entry.1 = -2 ∨ entry.1 = 0)) = true := by
    rcases hn with rfl | rfl <;> decide
  have hclass (i : V) : dev A i = -2 ∨ dev A i = 0 := by
    have hmem : dev A i ∈ profileDeviations := by
      obtain ⟨hl, hh⟩ := dev_range h i
      simp [profileDeviations, nonzeroDeviations]
      omega
    have hbin : (dev A i, deviationCount A (dev A i)) ∈ profileOf A :=
      List.mem_map.mpr ⟨_, hmem, rfl⟩
    have hocc : 0 < deviationCount A (dev A i) :=
      Finset.card_pos.mpr ⟨i, by simp⟩
    rw [hp] at hbin
    rcases of_decide_eq_true (List.all_eq_true.mp hmask _ hbin) with hz | hx
    · exact False.elim (Nat.ne_of_gt hocc hz)
    · exact hx
  have hxsum : devSum A = -2 * (n : ℤ) := by
    change (∑ j, id (dev A j)) = _
    rw [← sum_profileOf h id, hp]
    rcases hn with rfl | rfl <;> decide
  have hsmall : devSum A ≤ -4 := by rcases hn with he | he <;> omega
  have hdvd : (4 : ℤ) ∣ devSum A := by rcases hn with he | he <;> omega
  have hvariation : variation A = -2 * devSum A := by
    unfold variation devSum
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rcases hclass j with hx | hx <;> norm_num [hx]
  have hdiv (j : V) : (2 : ℤ) ∣ dev A j - 0 := by
    rcases hclass j with hx | hx <;> norm_num [hx]
  have hrow (i : V) : 2 ≤ rowDeficit A i := by
    have hnonneg := row_deficit_nonnegative h i
    have hc := row_deficit_congruence 2 0 hdiv i
    rcases hclass i with hx | hx <;> norm_num [hx] at hc <;> omega
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
  rw [global_deficit_sum h.symm, hvariation] at hsum
  norm_num at hsum
  omega

theorem minusTwoProfile_in_parity (n : ℕ) (hn : n = 2 ∨ n = 4) :
    minusTwoProfile n ∈ parityProfiles := by
  apply conditionalCandidate_mem_parity
  rcases hn with rfl | rfl <;> decide

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem minusTwoProfile_is_new (n : ℕ) (hn : n = 2 ∨ n = 4) :
    minusTwoProfile n ∉ allCertifiedProfiles := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem minusTwoProfiles_distinct : minusTwoProfile 2 ≠ minusTwoProfile 4 := by decide

def certifiedProfileExclusions : List Profile :=
  minusTwoProfile 2 :: minusTwoProfile 4 :: allCertifiedProfiles

theorem certifiedProfileExclusions_count : certifiedProfileExclusions.length = 529 := by
  simp only [certifiedProfileExclusions, List.length_cons, allCertifiedProfiles_count]

theorem certifiedProfileExclusions_nodup : certifiedProfileExclusions.Nodup := by
  simp only [certifiedProfileExclusions, List.nodup_cons, List.mem_cons, not_or]
  exact ⟨⟨minusTwoProfiles_distinct, minusTwoProfile_is_new 2 (Or.inl rfl)⟩,
    minusTwoProfile_is_new 4 (Or.inr rfl), allCertifiedProfiles_nodup⟩

theorem certifiedProfileExclusions_sound (h : Avoiding A) {p : Profile}
    (hp : p ∈ certifiedProfileExclusions) : p ∈ parityProfiles ∧ profileOf A ≠ p := by
  simp only [certifiedProfileExclusions, List.mem_cons] at hp
  rcases hp with he | he | hold
  · subst p
    exact ⟨minusTwoProfile_in_parity 2 (Or.inl rfl), minusTwoProfile_excluded h 2 (Or.inl rfl)⟩
  · subst p
    exact ⟨minusTwoProfile_in_parity 4 (Or.inr rfl), minusTwoProfile_excluded h 4 (Or.inr rfl)⟩
  · exact allCertifiedProfiles_excluded h hold

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.row_deficit_congruence
#print axioms LeapsInBounds.Proofs.BookRamsey611.minusTwoProfile_excluded
#print axioms LeapsInBounds.Proofs.BookRamsey611.minusTwoProfile_is_new
#print axioms LeapsInBounds.Proofs.BookRamsey611.certifiedProfileExclusions_sound
