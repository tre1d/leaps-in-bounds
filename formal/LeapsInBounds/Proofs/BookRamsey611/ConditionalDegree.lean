module

public import LeapsInBounds.Proofs.BookRamsey611.ConditionalPairBudget

@[expose] public section

/-!
# Degree bounds from ruled-out colors

If one color is ruled out for several neighbor classes, their vertices must
all fit within the opposite-color degree of the central vertex.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

def classMark (ys : List ℤ) (y : ℤ) : ℤ := if y ∈ ys then 1 else 0

def selectedDeviationCount (p : Profile) (x : ℤ) (ys : List ℤ) : ℤ :=
  profileTotal p (classMark ys) - classMark ys x

def oppositeDegree (x : ℤ) (red : Bool) : ℤ := if red then 18 - x else 16 + x

theorem selected_count_le_opposite_degree (h : Avoiding A) (i : V) (ys : List ℤ)
    (red : Bool)
    (hforbid : ∀ y ∈ ys, conditionalColorOK (profileOf A) (dev A i) y red = false) :
    selectedDeviationCount (profileOf A) (dev A i) ys ≤ oppositeDegree (dev A i) red := by
  let others := (Finset.univ : Finset V).erase i
  have hcount : (∑ j ∈ others, classMark ys (dev A j)) =
      selectedDeviationCount (profileOf A) (dev A i) ys := by
    rw [selectedDeviationCount, sum_profileOf h]
    have hs := Finset.sum_erase_add (Finset.univ : Finset V)
      (fun j => classMark ys (dev A j)) (Finset.mem_univ i)
    change (∑ j ∈ others, classMark ys (dev A j)) + _ = _ at hs
    omega
  have hdegree : (∑ j ∈ others, A i j) = deg A i := by
    simp [others, h.loopless, deg]
  have hcard : others.card = 34 := by simp [others]
  have hstep (j : V) (hj : j ∈ others) :
      classMark ys (dev A j) ≤ if red then 1 - A i j else A i j := by
    have hij := Ne.symm (Finset.mem_erase.mp hj).1
    by_cases hm : dev A j ∈ ys
    · have hbad := hforbid _ hm
      have hgood := conditionalColorOK_of_avoiding h hij
      cases red
      · rcases h.binary i j with ha | ha
        · simp only [ha, show (0 : ℤ) ≠ 1 by decide, decide_false] at hgood
          rw [hbad] at hgood
          contradiction
        · simp [classMark, hm, ha]
      · rcases h.binary i j with ha | ha
        · simp [classMark, hm, ha]
        · simp only [ha, decide_true] at hgood
          rw [hbad] at hgood
          contradiction
    · cases red <;> rcases h.binary i j with ha | ha <;> simp [classMark, hm, ha]
  rw [← hcount]
  calc
    (∑ j ∈ others, classMark ys (dev A j)) ≤ ∑ j ∈ others, (if red then 1 - A i j else A i j) :=
      Finset.sum_le_sum hstep
    _ = oppositeDegree (dev A i) red := by
      cases red
      · simp [hdegree, oppositeDegree, dev]
      · simp [Finset.sum_sub_distrib, hcard, hdegree, oppositeDegree, dev]
        ring

theorem occupied_pair_has_color (h : Avoiding A) {x y : ℤ} {n m : ℕ}
    (hx : (x,n) ∈ profileOf A) (hy : (y,m) ∈ profileOf A)
    (hn : 0 < n) (hm : 0 < m) (hne : x ≠ y) :
    conditionalColorOK (profileOf A) x y false = true ∨
      conditionalColorOK (profileOf A) x y true = true := by
  obtain ⟨i, hi⟩ := positive_profile_bin_occurs hx hn
  obtain ⟨j, hj⟩ := positive_profile_bin_occurs hy hm
  have hij : i ≠ j := by
    intro he
    subst j
    exact hne (hi.symm.trans hj)
  have hc := conditionalColorOK_of_avoiding h hij
  rw [hi, hj] at hc
  rcases h.binary i j with ha | ha
  · left
    simpa [ha] using hc
  · right
    simpa [ha] using hc

/-- The data check performed before testing any occupied degree classes. -/
def conditionalCandidateOK (p : Profile) : Bool :=
  decide (p.map Prod.fst = profileDeviations ∧ (p.map Prod.snd).sum = 35 ∧
    profileTotal p deviationCost ≤ 70 ∧ profileTotal p id % 2 = 0 ∧
    profileOddCount p ≤ profileDeficitBudget p)

theorem conditionalCandidate_mem_parity {p : Profile} (hp : conditionalCandidateOK p = true) :
    p ∈ parityProfiles := by
  have hinfo := of_decide_eq_true hp
  obtain ⟨hclasses, hcard, hcost, heven, hbudget⟩ := hinfo
  exact List.mem_filter.mpr ⟨(mem_initialProfiles p).mpr ⟨hclasses, hcard, hcost, heven⟩,
    decide_eq_true hbudget⟩

def hasOccupiedBin (p : Profile) (x : ℤ) : Bool :=
  p.any fun (y,n) => decide (y = x ∧ 0 < n)

theorem exists_occupied_bin {p : Profile} {x : ℤ} (h : hasOccupiedBin p x = true) :
    ∃ n : ℕ, (x,n) ∈ p ∧ 0 < n := by
  obtain ⟨⟨y,n⟩, hmem, hcond⟩ := List.any_eq_true.mp h
  obtain ⟨hxy, hn⟩ := of_decide_eq_true hcond
  change y = x at hxy
  subst y
  exact ⟨n, hmem, hn⟩

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.selected_count_le_opposite_degree
#print axioms LeapsInBounds.Proofs.BookRamsey611.occupied_pair_has_color
