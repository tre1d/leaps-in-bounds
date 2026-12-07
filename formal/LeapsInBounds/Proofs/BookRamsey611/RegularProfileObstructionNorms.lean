module

public import Mathlib.Data.Int.Sqrt
public import Mathlib.Data.Rat.Lemmas

@[expose] public section

/-!
# Integer certificates for the regular degree profile

Coefficient lists are in increasing order. The first check verifies the
cyclotomic product identity at each order. The second evaluates the
corresponding real cyclotomic polynomial at eleven via the recurrence for
the sums `z^j + z⁻ʲ`.
-/

namespace LeapsInBounds.Proofs.BookRamsey611

/-- Cyclotomic coefficient certificates for the possible arc orbit orders. -/
def regularCyclotomicCoefficients : Nat → List Int
  | 1 => [-1, 1]
  | 2 => [1, 1]
  | 3 => [1, 1, 1]
  | 4 => [1, 0, 1]
  | 5 => [1, 1, 1, 1, 1]
  | 6 => [1, -1, 1]
  | 7 => [1, 1, 1, 1, 1, 1, 1]
  | 8 => [1, 0, 0, 0, 1]
  | 9 => [1, 0, 0, 1, 0, 0, 1]
  | 10 => [1, -1, 1, -1, 1]
  | 11 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 12 => [1, 0, -1, 0, 1]
  | 13 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 14 => [1, -1, 1, -1, 1, -1, 1]
  | 15 => [1, -1, 0, 1, -1, 1, 0, -1, 1]
  | 16 => [1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 17 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 18 => [1, 0, 0, -1, 0, 0, 1]
  | 19 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 20 => [1, 0, -1, 0, 1, 0, -1, 0, 1]
  | 21 => [1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1]
  | 22 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 23 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 24 => [1, 0, 0, 0, -1, 0, 0, 0, 1]
  | 25 => [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1]
  | 26 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 27 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 28 => [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]
  | 29 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 30 => [1, 1, 0, -1, -1, -1, 0, 1, 1]
  | 31 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 32 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 33 => [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1]
  | 34 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 35 => [1, -1, 0, 0, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, 0, 0, -1, 1]
  | 36 => [1, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1]
  | 37 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 38 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 39 => [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1]
  | 40 => [1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1]
  | 41 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 42 => [1, 1, 0, -1, -1, 0, 1, 0, -1, -1, 0, 1, 1]
  | 43 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 44 => [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]
  | 45 => [1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1]
  | 46 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1]
  | 47 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 48 => [1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1]
  | 49 => [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0,
      0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]
  | 50 => [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 1]
  | 51 => [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0, -1, 1, 0, -1, 1, 0,
      -1, 1, 0, -1, 1, 0, -1, 1]
  | 52 => [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1]
  | 53 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 54 => [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1]
  | 55 => [1, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, 0, -1, 0, 0, 1, 0, -1, 0, 0, 1, 0, 0, -1, 0, 1,
      0, 0, -1, 0, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1]
  | 56 => [1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 1]
  | 57 => [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, 0, -1, 1, 0, -1, 1,
      0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1]
  | 58 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1,
      -1, 1, -1, 1, -1, 1]
  | 59 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1]
  | 60 => [1, 0, 1, 0, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, 1, 0, 1]
  | 61 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1]
  | 62 => [1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1, -1, 1,
      -1, 1, -1, 1, -1, 1, -1, 1]
  | 63 => [1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, -1, 0,
      0, 1, 0, 0, 0, 0, 0, -1, 0, 0, 1]
  | 64 => [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 1]
  | 65 => [1, -1, 0, 0, 0, 1, -1, 0, 0, 0, 1, -1, 0, 1, -1, 1, -1, 0, 1, -1, 1, -1, 0, 1, -1,
      1, 0, -1, 1, -1, 1, 0, -1, 1, -1, 1, 0, -1, 1, 0, 0, 0, -1, 1, 0, 0, 0, -1, 1]
  | 66 => [1, 1, 0, -1, -1, 0, 1, 1, 0, -1, -1, -1, 0, 1, 1, 0, -1, -1, 0, 1, 1]
  | 67 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 68 => [1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1, 0, -1, 0, 1,
      0, -1, 0, 1, 0, -1, 0, 1]
  | 69 => [1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 0, 1, -1, 1, 0,
      -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1, 0, -1, 1]
  | 70 => [1, 1, 0, 0, 0, -1, -1, -1, -1, 0, 1, 1, 1, 1, 1, 0, -1, -1, -1, -1, 0, 0, 0, 1, 1]
  | _ => []

def regularAddCoefficients : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x + y) :: regularAddCoefficients xs ys

def regularMulCoefficients : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys =>
    regularAddCoefficients (ys.map (x * ·)) (0 :: regularMulCoefficients xs ys)

def regularCyclotomicProduct (n : Nat) : List Int :=
  ((List.range' 1 n).filter (fun d => n % d == 0)).foldl
    (fun p d => regularMulCoefficients p (regularCyclotomicCoefficients d)) [1]

/-- At each positive order through 70, the listed polynomials for its divisors
multiply to `X^n - 1`. -/
theorem regularCyclotomic_product (n : Fin 70) :
    regularCyclotomicProduct (n.val + 1) = [-1] ++ List.replicate n.val 0 ++ [1] := by
  revert n
  decide +kernel

def regularPowerSumPair : Nat → Int × Int
  | 0 => (2, 11)
  | j + 1 =>
    let (a, b) := regularPowerSumPair j
    (b, 11 * b - a)

/-- Evaluate `z^j + z⁻ʲ` at `z + z⁻¹ = 11`. -/
def regularPowerSum (j : Nat) : Int := (regularPowerSumPair j).1

theorem regularPowerSum_recurrence (j : Nat) :
    regularPowerSum (j + 2) = 11 * regularPowerSum (j + 1) - regularPowerSum j := rfl

/-- The order-two eigenvalue is `-2`. For larger orders the upper
half of the reciprocal cyclotomic polynomial gives the norm evaluation. -/
def regularNorm (n : Nat) : Int :=
  if n = 2 then 13 else
    let coefficients := regularCyclotomicCoefficients n
    let center := coefficients.length / 2
    coefficients[center]! + ((List.range' 1 center).map
      (fun j => coefficients[center + j]! * regularPowerSum j)).sum

def regularChebyshevPair : Nat → List Int × List Int
  | 0 => ([2], [0, 1])
  | j + 1 =>
    let (a, b) := regularChebyshevPair j
    (b, regularAddCoefficients (0 :: b) (a.map (- ·)))

/-- Coefficients of the polynomial in `z + z⁻¹` obtained from the reciprocal
cyclotomic polynomial after dividing by its central power of `z`. -/
def regularRealCyclotomicCoefficients (n : Nat) : List Int :=
  let c := regularCyclotomicCoefficients n
  let s := c.length / 2
  (List.range' 1 s).foldl (fun p j =>
    regularAddCoefficients p ((regularChebyshevPair j).1.map (c[s + j]! * ·)))
    [c[s]!]

/-- For a coefficient list of degree `s`, compute `X^s f(X + X⁻¹)`. -/
def regularHomogeneousTransform : List Int → List Int
  | [] => []
  | [a] => [a]
  | a :: b :: bs => regularAddCoefficients (List.replicate (bs.length + 1) 0 ++ [a])
      (regularMulCoefficients [1, 0, 1] (regularHomogeneousTransform (b :: bs)))

def regularHorner (x : Int) : List Int → Int
  | [] => 0
  | a :: as => a + x * regularHorner x as

private theorem regularRealCyclotomic_check (n : Fin 68) :
    let c := regularCyclotomicCoefficients (n.val + 3)
    let s := c.length / 2
    let p := regularRealCyclotomicCoefficients (n.val + 3)
    regularHomogeneousTransform p = c ∧ c.length = 2 * s + 1 ∧ c[2 * s]? = some 1 ∧
      p.length = s + 1 ∧ p[s]? = some 1 ∧ regularHorner 11 p = regularNorm (n.val + 3) := by
  revert n
  decide +kernel

/-- The transformed lists match the full cyclotomic coefficients, both
lists are monic with the stated degrees, and the evaluation at eleven is
the checked nonsquare integer. -/
theorem regularRealCyclotomic_certificate {n : Nat} (hlo : 3 ≤ n) (hhi : n ≤ 70) :
    let c := regularCyclotomicCoefficients n
    let s := c.length / 2
    let p := regularRealCyclotomicCoefficients n
    regularHomogeneousTransform p = c ∧ c.length = 2 * s + 1 ∧ c[2 * s]? = some 1 ∧
      p.length = s + 1 ∧ p[s]? = some 1 ∧ regularHorner 11 p = regularNorm n := by
  have hn : n - 3 + 3 = n := by omega
  have h := regularRealCyclotomic_check ⟨n - 3, by omega⟩
  simpa only [hn] using h

private theorem regularNorm_sqrt_check (n : Fin 69) :
    Int.sqrt (regularNorm (n.val + 2)) * Int.sqrt (regularNorm (n.val + 2)) ≠
      regularNorm (n.val + 2) := by
  revert n
  decide +kernel

/-- Every nontrivial order allowed by the positive deficit arc shift has a
nonsquare norm evaluation. -/
theorem regularNorm_not_square {n : Nat} (hlo : 2 ≤ n) (hhi : n ≤ 70) :
    ¬ IsSquare (regularNorm n : Rat) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨a, ha⟩
  have hs := (Int.exists_mul_self _).mp ⟨a, ha.symm⟩
  have hc := regularNorm_sqrt_check ⟨n - 2, by omega⟩
  have hn : n - 2 + 2 = n := by omega
  exact hc (by simpa only [hn] using hs)

end LeapsInBounds.Proofs.BookRamsey611

#print axioms LeapsInBounds.Proofs.BookRamsey611.regularCyclotomic_product
#print axioms LeapsInBounds.Proofs.BookRamsey611.regularRealCyclotomic_certificate
#print axioms LeapsInBounds.Proofs.BookRamsey611.regularNorm_not_square
