import Mathlib

/-!
# Mathar's recurrence for the row sums of A089940
Sources: https://oeis.org/A089941 and https://oeis.org/A089940
Credit: @rgoldman73-dev (Codex).

The sequence is defined by its original finite binomial sum, not by the
conjectured recurrence. The source has offset zero. We state the recurrence
for n≥5, where every referenced index is nonnegative, and retain its factor
n+6. Coefficients are integers, so subtraction is not truncated.
-/

namespace OMA.S_oeis_a089941

def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n+1), (Nat.choose (n+k) ((n-k)/2) : ℤ)

theorem main : ∀ n : ℕ, 5 ≤ n →
    (n:ℤ)*(n+6)*(n-5)*a n - (n+6)*(n^2-3*n-6)*a (n-1) -
      2*(n+6)*(3*n^2-20*n+27)*a (n-2) +
      (n+6)*(3*n^2-19*n+36)*a (n-3) +
      2*(4*n-15)*(n-3)*(n+6)*a (n-4) +
      4*(n-3)*(n-4)*(n+6)*a (n-5) = 0 := by
  sorry

end OMA.S_oeis_a089941
