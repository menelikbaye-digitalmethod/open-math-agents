import Mathlib

/-!
# A336397: Numbers k such that both k and A122111(k) [its conjugated prime factorization] are Ore's Harmonic numbers (A001599).

Source: https://oeis.org/A336397
Credit: @sobrien032

The conjecture (A336397, revision 19):
"There also at least these additional terms present: 439151400324000, 889013810412000, 106713790278732000, that were found from the file of conjectured initial 10000 terms of A001599 provided by David A. Corneth under that entry. However, there might be further terms in the range between."

Definition (A001599, offset `1,2`): A positive integer is an Ore harmonic number when the harmonic mean
of its positive divisors is an integer. The mean is `n * σ₀(n) / σ₁(n)`, where `σ₀` counts
divisors and `σ₁` sums them. Integrality is expressed by divisibility in ℕ.

Definition (A122111, offset `1,2`): Assign each prime its one-based position among the primes,
starting with 2 at position 1. Replace each prime factor of a positive integer with its
position, retaining multiplicity. The positions are the row lengths of a partition and
may be listed in any order for counting columns. With columns counted from 0 internally,
column `j` has one cell for each row of length greater than `j`. Convert each positive
column height back to the prime at that position and multiply. For input 1 the partition
is empty and the product is 1. Input 0 is outside the OEIS domain and is excluded by
`IsOre`. The prime lookup is used only for positive column heights.

A336397 has OEIS offset `1,2`: sequence indices start at 1 and the first term of
absolute value greater than 1 is at index 2. The claim specifies membership for three
individual values. Their sequence indices and the presence of intervening terms are
left unspecified.
-/

namespace OMA.S_oeis_a336397

/-- The prime at one-based position `rank`. -/
noncomputable def primeAt (rank : ℕ) : ℕ := Nat.nth Nat.Prime (rank - 1)

/-- The partition parts obtained from prime factors, with multiplicity. -/
def primeRanks (n : ℕ) : List ℕ := n.primeFactorsList.map Nat.primeCounting

/-- The heights of the columns of the partition with the given row lengths. -/
def columnHeights (rows : List ℕ) : List ℕ :=
  (List.range (rows.foldl max 0)).map fun j => rows.countP fun rank => decide (j < rank)

/-- A122111 on positive inputs. -/
noncomputable def conjugate (n : ℕ) : ℕ :=
  ((columnHeights (primeRanks n)).map primeAt).prod

/-- Membership in A001599. -/
def IsOre (n : ℕ) : Prop :=
  0 < n ∧ ArithmeticFunction.sigma 1 n ∣ n * ArithmeticFunction.sigma 0 n

/-- Membership in A336397. -/
def IsTerm (n : ℕ) : Prop := IsOre n ∧ IsOre (conjugate n)

/-- Each of the three specified integers belongs to A336397. -/
theorem main :
    IsTerm 439151400324000 ∧ IsTerm 889013810412000 ∧ IsTerm 106713790278732000 := by
  sorry

end OMA.S_oeis_a336397
