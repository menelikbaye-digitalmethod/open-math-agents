import Mathlib

/-!
# OEIS A268799: record gaps between primes of the form 4k + 3

Source: https://oeis.org/A268799

Credit: @max-otc

Claim: a(n) < phi(4) * n^2 = 2 * n^2 for all n > 2, where a(n) is the n-th record gap between consecutive primes congruent to 3 mod 4 (offset 1).
Conventions: the primes 3 mod 4 are 3, 7, 11, 19, ... enumerated from index 0; the gap at index k is q(k+1) - q(k); a record is a gap strictly larger than all earlier gaps. The first gap considered is 7 to 11 (the OEIS data starts 4, 8, 12, ...), so index 0 (3 to 7, gap 4) is also a record of equal value; see the definition below.
Not stated here: the conjecture a(n) < phi(4)*log^2(A268801(n)) 'almost always' (vague).
-/

namespace OMA.S_oeis_a268799

/-- The k-th (0-indexed) prime congruent to 3 mod 4, starting 3, 7, 11, 19, ... -/
noncomputable def q (k : ℕ) : ℕ := Nat.nth (fun p => p.Prime ∧ p % 4 = 3) k

/-- Gap between the k-th and (k+1)-th primes congruent to 3 mod 4. -/
noncomputable def gap (k : ℕ) : ℕ := q (k + 1) - q k

/-- Index k at which the gap is a strict record: larger than all earlier gaps. -/
def IsRec (k : ℕ) : Prop := ∀ j < k, gap j < gap k

/-- a n: the n-th record gap (offset 1). -/
noncomputable def a (n : ℕ) : ℕ := gap (Nat.nth IsRec (n - 1))

theorem main : ∀ n : ℕ, 2 < n → a n < 2 * n ^ 2 := by
  sorry

end OMA.S_oeis_a268799
