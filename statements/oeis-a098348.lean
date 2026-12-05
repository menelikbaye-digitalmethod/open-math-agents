import Mathlib

/-!
# Ordered factorizations of a hook-type integer (OEIS A098348)

Source: https://oeis.org/A098348, Alford Arnold's array and Peter Bala's
conjecture of April 20, 2012. Write the prime signature as one prime
occurring `r + 1` times and `m` further distinct primes occurring once.
Then the OEIS row is `r + m + 1` and its column is `m + 1`.
-/

namespace OMA.S_oeis_a098348

/-- Ways to place labelled objects into labelled boxes, using every box.
Remove the last object. Either its box remains occupied, or it was alone
and the preceding objects occupied all the other boxes. -/
def ontoWays : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | m + 1, b + 1 => (b + 1) * (ontoWays m (b + 1) + ontoWays m b)

/-- Count ordered factorizations into factors greater than one. When there
are `l + 1` factors, choose the `b` positions that receive singleton primes
and place those labelled primes onto them. Each remaining position must
receive at least one copy of the repeated prime. Distributing its remaining
copies over all positions by stars and bars gives `(r + b).choose l`.
There can be at most `r + b + 1` positions. Each distribution determines
the ordered factors uniquely by prime factorization. -/
def hookCount (r m : ℕ) : ℕ :=
  ∑ b ∈ Finset.range (m + 1), ontoWays m b *
    ∑ l ∈ Finset.range (r + b + 1), (l + 1).choose b * (r + b).choose l

/-- Bala's formula. The inner index is shifted by one. Binomial
coefficients below the original lower summation bound vanish. -/
theorem main : ∀ r m : ℕ, hookCount r m =
    ∑ j ∈ Finset.range (r + 1), 2 ^ (r - j) * r.choose j *
      (2 ^ j * ∑ i ∈ Finset.range (m + 1),
        (i + 1).choose (j + 1) * i.factorial * Nat.stirlingSecond (m + 1) (i + 1)) := by
  sorry

end OMA.S_oeis_a098348
