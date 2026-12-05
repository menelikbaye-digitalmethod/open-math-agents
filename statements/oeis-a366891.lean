import Mathlib.Data.Nat.Factorization.Defs
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Divisors

/-!
# OEIS A366891: Equality of two restricted growth transforms

Source: https://oeis.org/A366891 (Antti Karttunen, CC BY-SA 4.0)
Original definition of A351040 (Feb 1, 2022 revision):
https://raw.githubusercontent.com/oeis/oeisdata/72c53dd50967ac7166f7d31bf79be95174ec5bc6/seq/A351/A351040.seq
Credit: @flash631

The Nov 4, 2023 conjecture refers to the original A351040, the restricted growth transform
of `(A000593, A336158, A336467)`. The Nov 23 revision at https://oeis.org/A351040 used
`(A336158, A206787, A336651)` and retained equality with the original as a conjecture.
The revised tuple agrees with the A366891 tuple after composition with A163511, since
https://oeis.org/A365425 gives `A365425(n) = A336158(A163511(n))`.
-/

namespace OMA.S_oeis_a366891

open scoped BigOperators

noncomputable section

/-- A163511 with prime index `j` as the current position, starting at `j = 0` for 2.
Read the binary digits from right to left. A zero contributes the current prime, an
interior one advances the prime index, and the leading one contributes the current prime. -/
def binaryPrimeProduct (j n : ℕ) : ℕ :=
  if n = 0 then 1
  else if n = 1 then Nat.nth Nat.Prime j
  else if n % 2 = 0 then Nat.nth Nat.Prime j * binaryPrimeProduct j (n / 2)
  else binaryPrimeProduct (j + 1) (n / 2)
termination_by n
decreasing_by all_goals omega

def a163511 (n : ℕ) : ℕ := binaryPrimeProduct 0 n

def oddPrimeFactors (m : ℕ) : Finset ℕ := m.factorization.support.filter (· ≠ 2)

/-- A336158, the least integer with the prime exponent multiset of the odd part. -/
def a336158 (m : ℕ) : ℕ :=
  let exponents := (oddPrimeFactors m).toList.map m.factorization
  let sorted := exponents.mergeSort (fun a b => decide (b ≤ a))
  sorted.zipIdx.foldl (fun acc (e, j) => acc * Nat.nth Nat.Prime j ^ e) 1

def a365425 (n : ℕ) : ℕ := a336158 (a163511 n)

/-- A206787, the sum of the odd squarefree divisors. -/
def a206787 (m : ℕ) : ℕ := ∏ p ∈ oddPrimeFactors m, (p + 1)

/-- A336651, the odd part after removing one copy of each odd prime factor. -/
def a336651 (m : ℕ) : ℕ := ∏ p ∈ oddPrimeFactors m, p ^ (m.factorization p - 1)

/-- A000593, the sum of the odd divisors. -/
def a000593 (m : ℕ) : ℕ := ∑ d ∈ m.divisors.filter (fun d => d % 2 = 1), d

/-- A336467, the completely multiplicative function with value 1 at 2 and the odd part
of `p + 1` at each odd prime `p`. -/
def a336467 (m : ℕ) : ℕ :=
  ∏ p ∈ oddPrimeFactors m, ((p + 1) / 2 ^ (p + 1).factorization 2) ^ m.factorization p

/-- The label of `f n` in the order of first appearances, starting at 1. -/
def restrictedGrowth {α : Type} [BEq α] (f : ℕ → α) (n : ℕ) : ℕ :=
  ((List.range (n + 1)).map f).eraseDups.idxOf (f n) + 1

def a366891 (n : ℕ) : ℕ :=
  restrictedGrowth (fun k => (a365425 k, a206787 (a163511 k), a336651 (a163511 k))) n

/-- The original A351040 has its first term at `m = 1`. -/
def a351040Original (m : ℕ) : ℕ :=
  restrictedGrowth (fun k => (a000593 (k + 1), a336158 (k + 1), a336467 (k + 1))) (m - 1)

theorem main :
    ∀ n : ℕ, a366891 n = restrictedGrowth (fun k => a351040Original (a163511 k)) n := by
  sorry

end

end OMA.S_oeis_a366891
