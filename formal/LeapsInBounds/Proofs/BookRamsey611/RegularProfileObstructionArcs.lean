module

public import LeapsInBounds.Proofs.BookRamsey611.RegularProfileObstruction
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Dynamics.PeriodicPts.Lemmas

@[expose] public section

/-!
# A reversible shift on the positive deficit arcs

The shift follows a unit edge by the other unit edge at its end. At a doubled
edge, it returns along that edge. Pullback by the head of an arc intertwines
the deficit matrix with the sum of this shift and its inverse.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

variable {A : V → V → ℤ}

/-- An oriented edge of positive deficit. -/
def RegularDeficitArc (A : V → V → ℤ) := {e : V × V // 0 < deficit A e.1 e.2}

namespace RegularDeficitArc

instance : Fintype (RegularDeficitArc A) :=
  inferInstanceAs (Fintype {e : V × V // 0 < deficit A e.1 e.2})

def tail (e : RegularDeficitArc A) : V := e.val.1

def head (e : RegularDeficitArc A) : V := e.val.2

theorem pos (e : RegularDeficitArc A) : 0 < deficit A e.tail e.head := e.property

theorem ne (h : Avoiding A) (e : RegularDeficitArc A) : e.tail ≠ e.head := by
  intro he
  have hp := e.pos
  rw [he, deficit_diag h] at hp
  exact (lt_irrefl _ hp)

theorem ext_tail_head {e f : RegularDeficitArc A} (ht : e.tail = f.tail)
    (hh : e.head = f.head) : e = f :=
  Subtype.ext (Prod.ext ht hh)

/-- Swap the ends of a positive arc. -/
def reverse (h : Avoiding A) (e : RegularDeficitArc A) : RegularDeficitArc A :=
  ⟨(e.head, e.tail), by simpa only [deficit_symm h.symm e.head e.tail] using e.pos⟩

theorem reverse_reverse (h : Avoiding A) (e : RegularDeficitArc A) :
    (e.reverse h).reverse h = e := rfl

theorem next_existsUnique (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (e : RegularDeficitArc A) :
    ∃! k, 0 < deficit A e.head k ∧ (k = e.tail ↔ deficit A e.tail e.head = 2) := by
  have hp : 0 < deficit A e.head e.tail := (e.reverse h).pos
  rcases regular_deficit_neighbors h hzero e.head with
    ⟨j, _, hj2, hj0⟩ | ⟨j, k, _, _, hjk, hj1, hk1, hzero'⟩
  · have hj : e.tail = j := by
      by_contra he
      rw [hj0 _ he] at hp
      exact lt_irrefl _ hp
    have hweight : deficit A e.tail e.head = 2 := by
      rwa [deficit_symm h.symm e.tail e.head, hj]
    exact ⟨e.tail, ⟨hp, iff_of_true rfl hweight⟩, fun _ hx => hx.2.mpr hweight⟩
  · have he : e.tail = j ∨ e.tail = k := by
      by_contra! hne
      rw [hzero' _ hne.1 hne.2] at hp
      exact lt_irrefl _ hp
    rcases he with he | he
    · have hweight : deficit A e.tail e.head ≠ 2 := by
        rw [deficit_symm h.symm e.tail e.head, he, hj1]
        decide
      have hk : k ≠ e.tail := by simpa only [he] using hjk.symm
      refine ⟨k, ⟨by omega, iff_of_false hk hweight⟩, fun l hl => ?_⟩
      by_contra hlk
      have hlj : l ≠ j := by simpa only [he] using mt hl.2.mp hweight
      have hz := hzero' l hlj hlk
      omega
    · have hweight : deficit A e.tail e.head ≠ 2 := by
        rw [deficit_symm h.symm e.tail e.head, he, hk1]
        decide
      have hj : j ≠ e.tail := by simpa only [he] using hjk
      refine ⟨j, ⟨by omega, iff_of_false hj hweight⟩, fun l hl => ?_⟩
      by_contra hlj
      have hlk : l ≠ k := by simpa only [he] using mt hl.2.mp hweight
      have hz := hzero' l hlj hlk
      omega

noncomputable def successor (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (e : RegularDeficitArc A) : RegularDeficitArc A :=
  ⟨(e.head, Classical.choose (next_existsUnique h hzero e)),
    (Classical.choose_spec (next_existsUnique h hzero e)).1.1⟩

theorem successor_tail (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (e : RegularDeficitArc A) : (e.successor h hzero).tail = e.head := rfl

theorem successor_head_eq_tail_iff (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (e : RegularDeficitArc A) :
    (e.successor h hzero).head = e.tail ↔ deficit A e.tail e.head = 2 :=
  (Classical.choose_spec (next_existsUnique h hzero e)).1.2

private theorem successor_reverse_successor (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (e : RegularDeficitArc A) :
    ((e.successor h hzero).reverse h).successor h hzero = e.reverse h := by
  refine ext_tail_head (by rfl) ?_
  symm
  apply (Classical.choose_spec (next_existsUnique h hzero ((e.successor h hzero).reverse h))).2
  refine ⟨(e.reverse h).pos, ?_⟩
  change e.tail = (e.successor h hzero).head ↔
    deficit A (e.successor h hzero).head e.head = 2
  rw [deficit_symm h.symm (e.successor h hzero).head e.head]
  constructor
  · intro he
    rw [← he, deficit_symm h.symm e.head e.tail]
    exact (successor_head_eq_tail_iff h hzero e).mp he.symm
  · intro hweight
    by_contra! hne
    have hsum : (∑ k, deficit A e.head k) = 2 := regular_rowDeficit hzero e.head
    have hsubset : {e.tail, (e.successor h hzero).head} ⊆ (Finset.univ : Finset V) :=
      Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsubset
      (fun k _ _ => deficit_nonnegative h e.head k)
    rw [Finset.sum_pair hne, hsum, hweight] at hle
    have hp := (e.reverse h).pos
    change 0 < deficit A e.head e.tail at hp
    omega

/-- The permutation taking one nonbacktracking step on a unit edge or
turning back along a doubled edge. -/
noncomputable def shift (h : Avoiding A) (hzero : ∀ i, dev A i = 0) :
    Equiv.Perm (RegularDeficitArc A) where
  toFun := successor h hzero
  invFun e := (((e.reverse h).successor h hzero).reverse h)
  left_inv e := by
    change (((e.successor h hzero).reverse h).successor h hzero).reverse h = e
    rw [successor_reverse_successor h hzero, reverse_reverse]
  right_inv e := by rw [successor_reverse_successor h hzero, reverse_reverse]

theorem shift_apply (h : Avoiding A) (hzero : ∀ i, dev A i = 0) (e : RegularDeficitArc A) :
    shift h hzero e = e.successor h hzero := rfl

theorem shift_symm_head (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (e : RegularDeficitArc A) :
    ((shift h hzero).symm e).head = e.tail := rfl

private theorem row_indicator (h : Avoiding A) (hzero : ∀ i, dev A i = 0)
    (e : RegularDeficitArc A) (x : V) :
    deficit A e.head x =
      (if x = e.tail then 1 else 0) +
        (if x = (e.successor h hzero).head then 1 else 0) := by
  have hp : 0 < deficit A e.head e.tail := (e.reverse h).pos
  have hnext : 0 < deficit A e.head (e.successor h hzero).head := (e.successor h hzero).pos
  have hstep := successor_head_eq_tail_iff h hzero e
  rw [deficit_symm h.symm e.tail e.head] at hstep
  rcases regular_deficit_neighbors h hzero e.head with
    ⟨j, _, hj2, hj0⟩ | ⟨j, k, _, _, hjk, hj1, hk1, hz⟩
  · have hj : e.tail = j := by
      by_contra he
      rw [hj0 _ he] at hp
      exact lt_irrefl _ hp
    have hs : (e.successor h hzero).head = e.tail := hstep.mpr (hj.symm ▸ hj2)
    rw [hs, hj]
    by_cases hx : x = j
    · simp [hx, hj2]
    · simp [hx, hj0 _ hx]
  · have support (l : V) (hl : 0 < deficit A e.head l) : l = j ∨ l = k := by
      by_contra! hne
      rw [hz _ hne.1 hne.2] at hl
      exact lt_irrefl _ hl
    have hw : deficit A e.head e.tail = 1 := by
      rcases support _ hp with he | he <;> simp [he, hj1, hk1]
    have hne : (e.successor h hzero).head ≠ e.tail := by
      intro he
      have he' := hstep.mp he
      omega
    have hpair : (e.tail = j ∧ (e.successor h hzero).head = k) ∨
        (e.tail = k ∧ (e.successor h hzero).head = j) := by
      rcases support _ hp with he | he <;> rcases support _ hnext with hs | hs
      · exact (hne (hs.trans he.symm)).elim
      · exact Or.inl ⟨he, hs⟩
      · exact Or.inr ⟨he, hs⟩
      · exact (hne (hs.trans he.symm)).elim
    have hf :
        deficit A e.head x = (if x = j then 1 else 0) + (if x = k then 1 else 0) := by
      by_cases hxj : x = j
      · simp [hxj, hj1, hjk]
      by_cases hxk : x = k
      · simp [hxk, hk1, hjk.symm]
      · simp [hxj, hxk, hz _ hxj hxk]
    rcases hpair with ⟨he, hs⟩ | ⟨he, hs⟩
    · simpa only [he, hs] using hf
    · simpa only [he, hs, add_comm] using hf

/-- Pulling a function back to arc heads turns the action of the deficit
matrix into the sum of the forward and backward shifts. -/
theorem deficit_mulVec_head {R : Type*} [Ring R] (h : Avoiding A)
    (hzero : ∀ i, dev A i = 0) (e : RegularDeficitArc A) (v : V → R) :
    ((deficitMatrix A).map (Int.cast : ℤ → R)).mulVec v e.head =
      v ((shift h hzero e).head) + v (((shift h hzero).symm e).head) := by
  simp only [shift_apply, shift_symm_head, Matrix.mulVec, dotProduct, Matrix.map_apply,
    deficitMatrix, Matrix.of_apply, row_indicator h hzero e, Int.cast_add, Int.cast_ite,
    Int.cast_one, Int.cast_zero, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact add_comm _ _

theorem head_surjective (h : Avoiding A) (hzero : ∀ i, dev A i = 0) :
    Function.Surjective (head : RegularDeficitArc A → V) := by
  intro i
  obtain ⟨j, _, hj, _⟩ | ⟨j, _, _, _, _, hj, _, _⟩ :=
    regular_deficit_neighbors h hzero i
  · refine ⟨⟨(j, i), ?_⟩, rfl⟩
    change 0 < deficit A j i
    rw [deficit_symm h.symm j i, hj]
    decide
  · refine ⟨⟨(j, i), ?_⟩, rfl⟩
    change 0 < deficit A j i
    rw [deficit_symm h.symm j i, hj]
    decide

/-- Every vertex is the tail of at most two positive arcs. -/
theorem card_le_seventy (h : Avoiding A) (hzero : ∀ i, dev A i = 0) :
    Fintype.card (RegularDeficitArc A) ≤ 70 := by
  classical
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv (tail (A := A))), Fintype.card_sigma]
  calc
    (∑ i : V, Fintype.card {e : RegularDeficitArc A // e.tail = i}) ≤ ∑ _ : V, 2 := by
      apply Finset.sum_le_sum
      intro i _
      let out : {e : RegularDeficitArc A // e.tail = i} → {j : V // 0 < deficit A i j} :=
        fun e => ⟨e.val.head,
          (congrArg (fun t => 0 < deficit A t e.val.head) e.property).mp e.val.pos⟩
      have hinj : Function.Injective out := by
        intro e f hef
        apply Subtype.ext
        exact ext_tail_head (e.property.trans f.property.symm) (congrArg Subtype.val hef)
      refine (Fintype.card_le_of_injective out hinj).trans ?_
      rcases regular_deficit_neighbors h hzero i with
        ⟨j, _, _, hz⟩ | ⟨j, k, _, _, hjk, _, _, hz⟩
      · have hb := Fintype.card_subtype_mono (fun x => 0 < deficit A i x) (· = j)
          (fun x hx => by
            by_contra he
            change 0 < deficit A i x at hx
            rw [hz x he] at hx
            exact lt_irrefl _ hx)
        simpa using hb.trans (show Fintype.card {x : V // x = j} ≤ 2 by simp)
      · have hb := Fintype.card_subtype_mono (fun x => 0 < deficit A i x)
          (fun x => x = j ∨ x = k) (fun x hx => by
            by_contra! he
            change 0 < deficit A i x at hx
            rw [hz x he.1 he.2] at hx
            exact lt_irrefl _ hx)
        exact hb.trans (Fintype.card_subtype_eq_or_eq_of_ne hjk).le
    _ = 70 := by simp

theorem shift_period (h : Avoiding A) (hzero : ∀ i, dev A i = 0) (e : RegularDeficitArc A) :
    ∃ n : Nat, 2 ≤ n ∧ n ≤ 70 ∧ Function.IsPeriodicPt (shift h hzero) n e := by
  let f := shift h hzero
  have hpos := Function.minimalPeriod_pos_of_mem_periodicPts (f.injective.mem_periodicPts e)
  have hne : Function.minimalPeriod f e ≠ 1 := by
    intro hn
    have hpt := Function.isPeriodicPt_minimalPeriod f e
    rw [hn] at hpt
    change (f : RegularDeficitArc A → RegularDeficitArc A)^[1] e = e at hpt
    have hfixed : f e = e := by simpa using hpt
    exact e.ne h ((congrArg tail hfixed).symm)
  refine ⟨Function.minimalPeriod f e, by omega, ?_, Function.isPeriodicPt_minimalPeriod f e⟩
  exact Function.minimalPeriod_le_card.trans (card_le_seventy h hzero)

end RegularDeficitArc

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.RegularDeficitArc.deficit_mulVec_head
