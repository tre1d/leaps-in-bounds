module

public import LeapsInBounds.Proofs.BookRamsey611.HighSumPairRule

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

/-- In the chosen color, the current row must fit its window. Its deficit, the
other row's window and the trace's bound limit the deficit of the other row. -/
def conditionalRowRule : RowPairRule where
  allows p x y d u red t :=
    let wx := conditionalRowWindow p x y red
    let wy := conditionalRowWindow p y x red
    let upper := min wy.2 (min u (pairAllowance p x y - d))
    highSumPairRule.allows p x y d u red t &&
      (decide (wx.1 ≤ d ∧ d ≤ wx.2 ∧ wy.1 ≤ upper) && pairDeficitFits x y d upper red t)
  sound := by
    intro A h i j hne u hu
    let p := profileOf A
    let x := dev A i
    let y := dev A j
    let d := rowDeficit A i
    let red := decide (A i j = 1)
    let wx := conditionalRowWindow p x y red
    let wy := conditionalRowWindow p y x red
    let upper := min wy.2 (min u (pairAllowance p x y - d))
    have hi : wx.1 ≤ d ∧ d ≤ wx.2 := conditionalRowWindow_contains h hne
    have hj : wy.1 ≤ rowDeficit A j ∧ rowDeficit A j ≤ wy.2 := by
      simpa only [wy, p, x, y, red, h.symm j i] using conditionalRowWindow_contains h hne.symm
    have hbudget : d + rowDeficit A j ≤ pairAllowance p x y := by
      simpa only [p, x, y, d, pairAllowance, profileDeficitBudget_eq h, profileOddCount_eq h]
        using pair_row_budget h hne
    have hupper : rowDeficit A j ≤ upper :=
      le_min hj.2 (le_min hu (by omega))
    change (highSumPairRule.allows p x y d u red (deficit A i j) &&
      (decide (wx.1 ≤ d ∧ d ≤ wx.2 ∧ wy.1 ≤ upper) &&
        pairDeficitFits x y d upper red (deficit A i j))) = true
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨highSumPairRule.sound h hne u hu, ⟨hi.1, hi.2, hj.1.trans hupper⟩,
      pairDeficitFits_actual h hne upper hupper⟩

def conditionalRowTraceBatch : List ShortTraceCertificate := [
  ⟨[0, 0, 2, 2, 8, 0, 0, 0, 0, 23], -2, [
    ⟨1, 1, 7, [(9, .oddRed)]⟩,
    ⟨-2, 2, 8, [(0, .weight (0))]⟩,
    ⟨-1, 1, 5, [(7, .budget), (9, .budget)]⟩,
    ⟨0, 0, 4, [(6, .budget), (8, .budget)]⟩,
    ⟨1, 5, 5, [(1, .oddRed), (3, .oddRed), (7, .budget)]⟩,
    ⟨-2, 1, 0, [(2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩,
  ⟨[0, 0, 4, 0, 2, 0, 0, 0, 0, 29], 0, [
    ⟨1, 3, 5, [(1, .weight (0)), (7, .weight (0)), (9, .oddRed)]⟩,
    ⟨-2, 0, 4, [(6, .budget), (8, .budget)]⟩,
    ⟨0, 0, 4, [(6, .budget), (8, .budget)]⟩,
    ⟨1, 5, 5, [(3, .oddRed)]⟩,
    ⟨-2, 0, 0, [(2, .budget), (4, .budget)]⟩,
    ⟨0, 1, 0, [(0, .weight (0)), (2, .budget), (4, .budget)]⟩]⟩,
  ⟨[0, 1, 1, 1, 4, 0, 0, 0, 0, 28], -2, [
    ⟨-3, 1, 3, [(5, .initialWeight (0)), (7, .initialWeight (0)), (9, .initialWeight (0))]⟩,
    ⟨1, 3, 7, [(1, .weight (0)), (9, .oddRed)]⟩,
    ⟨-3, 1, 1, [(3, .budget)]⟩,
    ⟨-2, 1, 0, [(0, .weight (0)), (2, .budget), (4, .budget), (6, .budget), (8, .budget)]⟩]⟩
]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem conditionalRowTraceBatch_checked :
    conditionalRowTraceBatch.all (shortTraceOKWith conditionalRowRule) = true := by
  decide +kernel

def conditionalRowTraceProfiles : List Profile :=
  conditionalRowTraceBatch.map shortTraceProfile

theorem conditionalRowTraceProfiles_count : conditionalRowTraceProfiles.length = 3 := rfl

theorem conditionalRowTraceProfiles_excluded {A : V → V → ℤ} (h : Avoiding A)
    {p : Profile} (hp : p ∈ conditionalRowTraceProfiles) : p ∈ parityProfiles ∧ profileOf A ≠ p :=
  checked_trace_batch_sound_with h conditionalRowRule _ conditionalRowTraceBatch_checked hp

#print axioms conditionalRowTraceBatch_checked
#print axioms conditionalRowTraceProfiles_excluded

end LeapsInBounds.Proofs.BookRamsey611
