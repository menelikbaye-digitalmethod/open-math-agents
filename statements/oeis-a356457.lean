import Mathlib

namespace OMA.S_oeis_a356457

/-- One candidate for each ordered pair of the two smaller distinct primes.
The equation determines the third prime uniquely as (m - pq)/(p + q).
Both smaller primes are at most sqrt(m), since q < r and qr ≤ m. -/
def representationCount (m : ℕ) : ℕ :=
  let candidates := (List.range (m.sqrt + 1)).filter (fun p => decide p.Prime)
  ((candidates.flatMap fun p => candidates.map fun q => (p, q)).filter
    fun (p, q) =>
      let r := (m - p * q) / (p + q)
      decide (p < q ∧ q < r ∧ r.Prime ∧ p*q + q*r + p*r = m)).length

/-- The arithmetic derivative of a product pqr of three distinct primes
is pq + qr + pr. The conjecture also identifies the first value with
exactly n representations with the first value with at least n. -/
theorem main :
    ∀ n m : ℕ, 0 < n →
      IsLeast {x : ℕ | 0 < x ∧ representationCount x = n} m →
      (∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p < q ∧ q < r ∧
        m = p*q + q*r + p*r) ∧
      IsLeast {x : ℕ | 0 < x ∧ n ≤ representationCount x} m := by
  sorry

end OMA.S_oeis_a356457
