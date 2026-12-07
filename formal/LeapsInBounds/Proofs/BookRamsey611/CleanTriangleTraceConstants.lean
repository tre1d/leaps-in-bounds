module

public import LeapsInBounds.Proofs.BookRamsey611.CheckedCleanTriangleCertificates
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

namespace LeapsInBounds.Proofs.BookRamsey611

open scoped BigOperators

theorem shiftedSignMatrix_trace (A : V → V → ℤ) :
    (shiftedSignMatrix A).trace = -105 - 2 * devSum A := by
  simp [Matrix.trace, Matrix.diag, shiftedSignMatrix_diag, devSum, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem shiftedSignMatrix_square_trace {A : V → V → ℤ} (h : Avoiding A) :
    (shiftedSignMatrix A * shiftedSignMatrix A).trace = 1505 + 12 * devSum A + 4 * variation A := by
  have hentry (i : V) : (shiftedSignMatrix A * shiftedSignMatrix A) i i =
      43 + 12 * dev A i + 4 * (dev A i)^2 := by
    rw [shiftedSignMatrix_square h]
    simp [Matrix.sub_apply, onesMatrix, deficitMatrix, deficit_diag h, zsmul_eq_mul]
    ring
  simp [Matrix.trace, Matrix.diag, hentry, devSum, variation, Finset.sum_add_distrib, ← Finset.mul_sum]

def cleanIntersectionResidual (c k : ℕ) : ℤ :=
  ((c : ℤ) * (c + 8) - 44 * k) * ((c : ℤ) - k) - 9 * (c : ℤ)^2

theorem clean_intersection_bound_eleven {k : ℕ} (hlt : k < 11) (heven : k % 2 = 0)
    (hnonneg : 0 ≤ cleanIntersectionResidual 11 k)
    (hintegral : cleanIntersectionResidual 11 k = 0 → (11 - k) ∣ 33) : k = 0 := by
  interval_cases k <;> norm_num [cleanIntersectionResidual] at *

theorem clean_intersection_bound_thirteen {k : ℕ} (hlt : k < 13) (heven : k % 2 = 0)
    (hnonneg : 0 ≤ cleanIntersectionResidual 13 k) : k ≤ 2 := by
  interval_cases k <;> norm_num [cleanIntersectionResidual] at *

def cleanEigenspaceLowerBound (c : CleanTriangleCertificate) : ℤ :=
  if c.cleanMax = 10 then 20 else 22

def cleanTraceObstruction (c : CleanTriangleCertificate) : Bool :=
  let e := cleanEigenspaceLowerBound c
  let x := profileTotal c.profile id
  let q := profileTotal c.profile (fun x => x ^ 2)
  decide ((c.cleanMax = 10 ∨ c.cleanMax = 12) ∧
    (35 - e) * (1505 + 12 * x + 4 * q - 44 * e) < (-105 - 2 * x)^2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem all_clean_trace_comparisons_checked :
    cleanTriangleCertificateBatches.flatten.all cleanTraceObstruction = true := by
  decide +kernel

theorem clean_trace_comparison {A : V → V → ℤ} (h : Avoiding A) {c : CleanTriangleCertificate}
    (hc : c ∈ cleanTriangleCertificateBatches.flatten) (hp : profileOf A = c.profile) :
    let e := cleanEigenspaceLowerBound c
    (c.cleanMax = 10 ∨ c.cleanMax = 12) ∧
      (35 - e) * ((shiftedSignMatrix A * shiftedSignMatrix A).trace - 44 * e) <
        (shiftedSignMatrix A).trace ^ 2 := by
  have hcheck := of_decide_eq_true (List.all_eq_true.mp all_clean_trace_comparisons_checked _ hc)
  rw [shiftedSignMatrix_square_trace h, shiftedSignMatrix_trace,
    ← show profileTotal (profileOf A) id = devSum A by rw [sum_profileOf h]; rfl,
    ← show profileTotal (profileOf A) (fun x => x ^ 2) = variation A by rw [sum_profileOf h]; rfl,
    hp]
  exact hcheck

#print axioms shiftedSignMatrix_square_trace
#print axioms all_clean_trace_comparisons_checked
#print axioms clean_trace_comparison

end LeapsInBounds.Proofs.BookRamsey611
