import Mathlib

/-!
# A188934: a recurring eigenvalue of the von Mangoldt matrices

Source: https://oeis.org/A188934, Mats Granvik, May 12, 2016.
Credit: @rgoldman73-dev (Codex).

The array A191898 has entry A023900(gcd(i,j)), where
A023900(t) = product over the distinct primes p dividing t of (1-p).
These are the explicit formulas published in A191898 and A023900.
The N by N matrix in the conjecture divides row i by i, with indices
1 through N; see also the executable definition in A260237.

HasEigenvalue writes the ordinary nonzero-eigenvector equation after
multiplying row i by its positive index. Values of the vector outside
1 through N are irrelevant. The unbounded-size statement is equivalent
to occurrence for infinitely many positive sizes.
-/

namespace OMA.S_oeis_a188934

def kernel (i j : ℕ) : ℝ :=
  ∏ p ∈ (Nat.gcd i j).primeFactors, (1 - (p : ℝ))

def HasEigenvalue (N : ℕ) (z : ℝ) : Prop :=
  ∃ v : ℕ → ℝ,
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ N ∧ v i ≠ 0) ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ N →
      (∑ j ∈ Finset.Icc 1 N, kernel i j * v j) = z * (i : ℝ) * v i

theorem main : ∀ B : ℕ, ∃ N : ℕ, B < N ∧
    HasEigenvalue N ((1 + Real.sqrt 17) / 4) := by
  sorry

end OMA.S_oeis_a188934
