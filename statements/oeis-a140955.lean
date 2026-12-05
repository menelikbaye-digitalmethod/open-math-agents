import Mathlib

/-!
# A140955: Even integers that do not have at least two partitions into 2 distinct primes.

Source: https://oeis.org/A140955

Claim (from the entry): "If A056636(3) = 128 (as is conjectured), then 38 is the last term in
the sequence." - Charles R Greathouse IV, Sep 07 2022.

Formalization notes.
* Data: 0, 2, 4, 6, 8, 10, 12, 14, 38 (offset 1), so the even integers range over n >= 0.
* `distinctReps n` counts unordered partitions n = p + q into primes p < q, so `inSeq n`
  (n is a term) says n is even and `distinctReps n < 2`.
* A056636(k) is the largest even integer which is the sum of two primes in at most k ways.
  `twoPrimeReps n` counts unordered representations n = p + q with primes p <= q (equal primes
  allowed), matching A056636 = 2, 12, 68, 128, ... ; `A056636 k` is the `sSup` of the even n
  with `twoPrimeReps n <= k` (in ℕ the `sSup` of an unbounded set is 0, so the hypothesis
  `A056636 3 = 128` says exactly that 128 is the largest such even number).
* "38 is the last term": 38 is a term and every term is at most 38.
-/

namespace OMA.S_oeis_a140955

/-- Number of ways to write n = p + q with primes p ≤ q. -/
def twoPrimeReps (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p ≤ n - p)).card

/-- Number of ways to write n = p + q with primes p < q. -/
def distinctReps (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun p => p.Prime ∧ (n - p).Prime ∧ p < n - p)).card

/-- A056636(k): largest even integer that is the sum of two primes in at most k ways. -/
noncomputable def A056636 (k : ℕ) : ℕ := sSup {n : ℕ | Even n ∧ twoPrimeReps n ≤ k}

/-- n is a term of A140955. -/
def inSeq (n : ℕ) : Prop := Even n ∧ distinctReps n < 2

theorem main : A056636 3 = 128 → inSeq 38 ∧ ∀ n : ℕ, inSeq n → n ≤ 38 := by
  sorry

end OMA.S_oeis_a140955
