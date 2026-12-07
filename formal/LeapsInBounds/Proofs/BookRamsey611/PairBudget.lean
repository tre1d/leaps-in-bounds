module

public import LeapsInBounds.Proofs.BookRamsey611.MatrixDeficit
public import LeapsInBounds.Proofs.BookRamsey611.NeighborBounds

@[expose] public section

/-!
# A shared deficit budget for a vertex pair

All other odd-deviation vertices already need one deficit unit each. This
gives a joint upper bound for both rows in the commutator inequality.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

theorem pair_row_budget (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    rowDeficit A i + rowDeficit A j ≤
      70 - 3 * variation A + devSum A - oddVertexCount A + dev A i % 2 + dev A j % 2 := by
  have hs : ({i, j} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have hb := Finset.sum_le_sum_of_subset_of_nonneg (f := fun k : V =>
    rowDeficit A k - dev A k % 2) hs (fun k _ _ => sub_nonneg.mpr (vertex_parity_le_row_deficit h k))
  rw [Finset.sum_pair hne, Finset.sum_sub_distrib, global_deficit_sum h.symm,
    ← odd_vertex_count_eq_sum] at hb
  omega

private theorem pair_deficit_le_ten (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    deficit A i j ≤ 10 := by
  rcases h.binary i j with hb | hr
  · have hc := blue_common h i j hne hb
    have hblue (a b : V) : 0 ≤ blueAdj A a b := by
      by_cases hab : a = b
      · simp [blueAdj, hab]
      · rcases h.binary a b with ha | ha <;> simp [blueAdj, hab, ha]
    have hn : 0 ≤ common (blueAdj A) i j := by
      unfold common
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (hblue i k) (hblue k j))
    omega
  · have hc := red_common h i j hr
    have hn : 0 ≤ common A i j := by
      unfold common
      exact Finset.sum_nonneg (fun k _ => mul_nonneg (entry_nonnegative h i k) (entry_nonnegative h k j))
    omega

def pairAllowance (p : Profile) (x y : ℤ) : ℤ :=
  profileDeficitBudget p - profileOddCount p + x % 2 + y % 2

def pairIncompatible (p : Profile) (x y : ℤ) : Bool :=
  let bound := pairAllowance p x y
  (List.range 11).all fun n =>
    let t : ℤ := n
    decide (bound < 2 * t + |(x-y) * (1 - (3+x+y) + 2*t)| ∧
      bound < 2 * t + |(x-y) * (1 + (3+x+y) + 2*t)|)

theorem pairIncompatible_eq_false (h : Avoiding A) {i j : V} (hne : i ≠ j) :
    pairIncompatible (profileOf A) (dev A i) (dev A j) = false := by
  have hd := deficit_nonnegative h i j
  have hcap := pair_deficit_le_ten h hne
  have hnat : ((deficit A i j).toNat : ℤ) = deficit A i j := Int.toNat_of_nonneg hd
  have hrange : (deficit A i j).toNat ∈ List.range 11 := List.mem_range.mpr (by omega)
  have hpair := (pair_deficit_bound h hne).trans (pair_row_budget h hne)
  rw [signMatrix_offdiag A hne] at hpair
  have hbudget : pairAllowance (profileOf A) (dev A i) (dev A j) =
      70 - 3 * variation A + devSum A - oddVertexCount A + dev A i % 2 + dev A j % 2 := by
    rw [pairAllowance, profileDeficitBudget_eq h, profileOddCount_eq h]
  cases heq : pairIncompatible (profileOf A) (dev A i) (dev A j)
  · rfl
  · have hboth := List.all_eq_true.mp heq _ hrange
    dsimp only at hboth
    rw [decide_eq_true_eq, hnat, hbudget] at hboth
    rcases h.binary i j with hb | hr
    · rw [hb] at hpair
      have hbad := hboth.1
      simp only [mul_zero, sub_zero, mul_one] at hpair
      exact False.elim ((not_lt_of_ge hpair) hbad)
    · rw [hr] at hpair
      have hbad := hboth.2
      simp only [mul_one, show (1 - 2 : ℤ) = -1 by decide, mul_neg, sub_neg_eq_add] at hpair
      exact False.elim ((not_lt_of_ge hpair) hbad)

theorem positive_profile_bin_occurs {x : ℤ} {n : ℕ}
    (hm : (x,n) ∈ profileOf A) (hn : 0 < n) :
    ∃ i : V, dev A i = x := by
  obtain ⟨y, _, he⟩ := List.mem_map.mp hm
  cases he
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hn
  exact ⟨i, (Finset.mem_filter.mp hi).2⟩

def passesPairBudget (p : Profile) : Bool :=
  p.all fun (x,n) => p.all fun (y,m) =>
    decide (n = 0 ∨ m = 0 ∨ x = y) || !(pairIncompatible p x y)

theorem profileOf_passesPairBudget (h : Avoiding A) : passesPairBudget (profileOf A) = true := by
  simp only [passesPairBudget, List.all_eq_true]
  rintro ⟨x,n⟩ hx ⟨y,m⟩ hy
  by_cases hh : n = 0 ∨ m = 0 ∨ x = y
  · simp [hh]
  · have hn : n ≠ 0 := fun he => hh (Or.inl he)
    have hm : m ≠ 0 := fun he => hh (Or.inr (Or.inl he))
    have hxy : x ≠ y := fun he => hh (Or.inr (Or.inr he))
    obtain ⟨i, hi⟩ := positive_profile_bin_occurs hx (Nat.pos_of_ne_zero hn)
    obtain ⟨j, hj⟩ := positive_profile_bin_occurs hy (Nat.pos_of_ne_zero hm)
    have hij : i ≠ j := by
      intro he
      subst j
      exact hxy (hi.symm.trans hj)
    have hp := pairIncompatible_eq_false h hij
    rw [hi, hj] at hp
    simp [hp]

def pairBudgetProfiles : List Profile := neighborProfiles.filter passesPairBudget

theorem avoiding_graph_mem_pairBudgetProfiles (G : SimpleGraph V)
    (hr : ¬ LeapsInBounds.BookRamsey.HasBook G 6) (hb : ¬ LeapsInBounds.BookRamsey.HasBook Gᶜ 11) :
    profileOf (graphMatrix G) ∈ pairBudgetProfiles :=
  List.mem_filter.mpr ⟨avoiding_graph_mem_neighborProfiles G hr hb,
    profileOf_passesPairBudget (avoiding_graphMatrix G hr hb)⟩

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.pair_row_budget
#print axioms LeapsInBounds.Proofs.BookRamsey611.avoiding_graph_mem_pairBudgetProfiles
