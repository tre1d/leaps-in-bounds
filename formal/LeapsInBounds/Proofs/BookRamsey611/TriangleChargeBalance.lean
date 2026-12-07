module

public import Mathlib.Tactic

@[expose] public section

/-!
# Weighted vertex, pair, and triple accounting

Section 3 of the `R(B₆,B₁₁)` proof balances endpoint charges against edges,
and wedge and page charges against triples. Ordered sums allow the balance to
be stated over any finite vertex type without choosing an ordering of vertices.
For an unordered certificate, the wedge charge is symmetric in its two outer
vertices and the page charge is symmetric in its two pair endpoints.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

def distinctTriple (i j k : α) : Prop := i ≠ j ∧ j ≠ k ∧ k ≠ i

/-- Sum over neighbors distinct from the fixed vertex. -/
def sumChargeNeighbors (i : α) (f : α → ℤ) : ℤ :=
  ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), f j

/-- Sum over third vertices distinct from both endpoints. -/
def sumChargeThirds (i j : α) (f : α → ℤ) : ℤ :=
  ∑ k ∈ Finset.univ.filter (fun k => j ≠ k ∧ k ≠ i), f k

def sumOrderedPairCharges (f : α → α → ℤ) : ℤ :=
  ∑ i, sumChargeNeighbors i (f i)

def sumOrderedTripleCharges (f : α → α → α → ℤ) : ℤ :=
  sumOrderedPairCharges fun i j => sumChargeThirds i j (f i j)

/-- The vertex and endpoint terms are doubled, and the wedge sum visits both orders. -/
def vertexChargeScore (base correction : α → ℤ) (endpoint : α → α → ℤ)
    (wedge : α → α → α → ℤ) (i : α) : ℤ :=
  2 * base i + 2 * correction i + 2 * sumChargeNeighbors i (endpoint i) +
    sumChargeNeighbors i (fun j => sumChargeThirds i j (wedge i j))

/-- The page charge minus the two endpoint charges of a pair. -/
def pairChargeScore (endpoint : α → α → ℤ) (page : α → α → α → ℤ) (i j : α) : ℤ :=
  sumChargeThirds i j (page i j) - endpoint i j - endpoint j i

/-- The three wedge charges and three page charges drawn from a triple. -/
def tripleChargeScore (wedge page : α → α → α → ℤ) (i j k : α) : ℤ :=
  -(wedge i j k + page i j k + (wedge j k i + page j k i) + (wedge k i j + page k i j))

private theorem sumOrderedPairCharges_swap (f : α → α → ℤ) :
    sumOrderedPairCharges (fun i j => f j i) = sumOrderedPairCharges f := by
  simp only [sumOrderedPairCharges, sumChargeNeighbors, Finset.sum_filter]
  calc
    (∑ i, ∑ j, if i ≠ j then f j i else 0) = ∑ i, ∑ j, if j ≠ i then f j i else 0 := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        simp only [show i ≠ j ↔ j ≠ i from ne_comm]
    _ = ∑ i, ∑ j, if i ≠ j then f i j else 0 := Finset.sum_comm

private theorem sumOrderedTripleCharges_mask (f : α → α → α → ℤ) :
    sumOrderedTripleCharges f = ∑ i, ∑ j, ∑ k, if i ≠ j ∧ j ≠ k ∧ k ≠ i then f i j k else 0 := by
  simp only [sumOrderedTripleCharges, sumOrderedPairCharges, sumChargeNeighbors,
    sumChargeThirds, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i ≠ j <;> simp [hij]

private theorem sumOrderedTripleCharges_rotate (f : α → α → α → ℤ) :
    sumOrderedTripleCharges (fun i j k => f j k i) = sumOrderedTripleCharges f := by
  simp only [sumOrderedTripleCharges_mask]
  calc
    (∑ i, ∑ j, ∑ k, if i ≠ j ∧ j ≠ k ∧ k ≠ i then f j k i else 0) =
        ∑ i, ∑ j, ∑ k, if j ≠ k ∧ k ≠ i ∧ i ≠ j then f j k i else 0 := by
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => by
          simp only [show (i ≠ j ∧ j ≠ k ∧ k ≠ i) ↔ (j ≠ k ∧ k ≠ i ∧ i ≠ j) by tauto]
    _ = ∑ j, ∑ i, ∑ k, if j ≠ k ∧ k ≠ i ∧ i ≠ j then f j k i else 0 := Finset.sum_comm
    _ = ∑ j, ∑ k, ∑ i, if j ≠ k ∧ k ≠ i ∧ i ≠ j then f j k i else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem sumOrderedTripleCharges_add (f g : α → α → α → ℤ) :
    sumOrderedTripleCharges (fun i j k => f i j k + g i j k) =
      sumOrderedTripleCharges f + sumOrderedTripleCharges g := by
  simp only [sumOrderedTripleCharges, sumOrderedPairCharges, sumChargeNeighbors, sumChargeThirds,
    Finset.sum_add_distrib]

private theorem sumOrderedTripleCharges_neg (f : α → α → α → ℤ) :
    sumOrderedTripleCharges (fun i j k => -f i j k) = -sumOrderedTripleCharges f := by
  simp only [sumOrderedTripleCharges, sumOrderedPairCharges, sumChargeNeighbors, sumChargeThirds,
    Finset.sum_neg_distrib]

/-- The weighted balance of vertex scores, ordered pair scores, and ordered triple scores. -/
theorem triangle_charge_balance (base correction : α → ℤ) (endpoint : α → α → ℤ)
    (wedge page : α → α → α → ℤ) :
    3 * (∑ i, vertexChargeScore base correction endpoint wedge i) +
        3 * sumOrderedPairCharges (pairChargeScore endpoint page) +
        sumOrderedTripleCharges (tripleChargeScore wedge page) =
      6 * ((∑ i, base i) + ∑ i, correction i) := by
  have vertices : (∑ i, vertexChargeScore base correction endpoint wedge i) =
      2 * (∑ i, base i) + 2 * (∑ i, correction i) + 2 * sumOrderedPairCharges endpoint +
        sumOrderedTripleCharges wedge := by
    simp only [vertexChargeScore, sumOrderedTripleCharges, sumOrderedPairCharges,
      Finset.sum_add_distrib, Finset.mul_sum]
  have pairs : sumOrderedPairCharges (pairChargeScore endpoint page) =
      sumOrderedTripleCharges page - 2 * sumOrderedPairCharges endpoint := by
    calc
      _ = sumOrderedTripleCharges page - sumOrderedPairCharges endpoint -
          sumOrderedPairCharges (fun i j => endpoint j i) := by
        simp only [pairChargeScore, sumOrderedTripleCharges, sumOrderedPairCharges,
          sumChargeNeighbors, Finset.sum_sub_distrib]
      _ = _ := by
        rw [sumOrderedPairCharges_swap endpoint]
        ring
  let charge := fun i j k => wedge i j k + page i j k
  have triples : sumOrderedTripleCharges (tripleChargeScore wedge page) =
      -3 * (sumOrderedTripleCharges wedge + sumOrderedTripleCharges page) := by
    change sumOrderedTripleCharges (fun i j k => -(charge i j k + charge j k i + charge k i j)) = _
    simp only [sumOrderedTripleCharges_neg, sumOrderedTripleCharges_add,
      sumOrderedTripleCharges_rotate (fun i j k => charge j k i),
      sumOrderedTripleCharges_rotate charge]
    have total : sumOrderedTripleCharges charge =
        sumOrderedTripleCharges wedge + sumOrderedTripleCharges page :=
      sumOrderedTripleCharges_add wedge page
    rw [total]
    ring
  rw [vertices, pairs, triples]
  ring

/-- Nonnegative local scores and a nonpositive correction preclude a negative base total. -/
theorem triangle_charge_base_nonneg (base correction : α → ℤ) (endpoint : α → α → ℤ)
    (wedge page : α → α → α → ℤ)
    (correctionNonpos : ∀ i, correction i ≤ 0)
    (vertexNonneg : ∀ i, 0 ≤ vertexChargeScore base correction endpoint wedge i)
    (pairNonneg : ∀ i j, i ≠ j → 0 ≤ pairChargeScore endpoint page i j)
    (tripleNonneg : ∀ i j k, distinctTriple i j k → 0 ≤ tripleChargeScore wedge page i j k) :
    0 ≤ ∑ i, base i := by
  have correctionTotal : (∑ i, correction i) ≤ 0 :=
    Finset.sum_nonpos fun i _ => correctionNonpos i
  have vertices : 0 ≤ ∑ i, vertexChargeScore base correction endpoint wedge i :=
    Finset.sum_nonneg fun i _ => vertexNonneg i
  have pairs : 0 ≤ sumOrderedPairCharges (pairChargeScore endpoint page) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj => ?_
    exact pairNonneg i j (Finset.mem_filter.mp hj).2
  have triples : 0 ≤ sumOrderedTripleCharges (tripleChargeScore wedge page) := by
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j hj =>
      Finset.sum_nonneg fun k hk => ?_
    exact tripleNonneg i j k ⟨(Finset.mem_filter.mp hj).2, (Finset.mem_filter.mp hk).2⟩
  linarith [triangle_charge_balance base correction endpoint wedge page]

/-- A certificate with nonnegative local scores and negative base total yields a contradiction. -/
theorem triangle_charge_contradiction (base correction : α → ℤ) (endpoint : α → α → ℤ)
    (wedge page : α → α → α → ℤ)
    (correctionNonpos : ∀ i, correction i ≤ 0)
    (vertexNonneg : ∀ i, 0 ≤ vertexChargeScore base correction endpoint wedge i)
    (pairNonneg : ∀ i j, i ≠ j → 0 ≤ pairChargeScore endpoint page i j)
    (tripleNonneg : ∀ i j k, distinctTriple i j k → 0 ≤ tripleChargeScore wedge page i j k)
    (baseNeg : (∑ i, base i) < 0) : False :=
  (not_lt_of_ge (triangle_charge_base_nonneg base correction endpoint wedge page
    correctionNonpos vertexNonneg pairNonneg tripleNonneg)) baseNeg

end LeapsInBounds.Proofs.BookRamsey611
