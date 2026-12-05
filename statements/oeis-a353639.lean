import Mathlib

/-!
# A353639: characteristic function of the odd n with A064989(sigma(n)) > A064989(n)

Source: https://oeis.org/A353639
Credit: @trnorga

`a(n) = 1` when `n` is odd and `A064989(sigma(n)) > A064989(n)`, and `0` otherwise. Here
`A000203` is `sigma`, the sum of the divisors; `A064989` shifts the prime factorization one step
towards the smaller primes (each odd prime `p` is replaced by the largest prime below it, and the
factor `2` is dropped); `A000035(n)` is `n % 2`; `A003961` shifts one step towards the larger
primes (each prime `p` is replaced by the least prime above it); `A326042(n) =
A064989(sigma(A003961(n)))`; `A348737(m) = 1` when `A326042(m) < m` and `0` otherwise; and
`A353638` is the companion of `A353639` with `<` in place of `>`.

The entry (Antti Karttunen, May 04 2022) conjectures, for `n > 1`,

`a(n) = A000035(n) * (1 - A348737(A064989(n))) = A000035(n) - A353638(n)`,

which is the statement below, with the four characteristic functions `A000035`, `A348737`,
`A353638` and `a` read in `ℤ` so that the subtraction is the entry's. Its content is that
`A064989(sigma(n))` and `A064989(n)` are never equal for odd `n > 1`, which is the comment in
A336702 that the odd terms there should lie in neither A348748 nor A348749.

Checked out of band: the definitions below reproduce the b-files of A353639, A353638, A348737,
A064989, A003961 and A326042 term by term (the first 100000 values of the first three, 20000 of
A326042, 10000 of A064989 and A003961), and the conjectured chain holds for every `n <= 100000`.
-/

namespace OMA.S_oeis_a353639

/-- `A003961`-step: the least prime strictly greater than `p`. -/
noncomputable def nextPrime (p : ℕ) : ℕ :=
  Nat.find (Nat.exists_infinite_primes (p + 1))

/-- The greatest prime at most `p - 1`, and `0` when there is none. -/
noncomputable def prevPrime (p : ℕ) : ℕ :=
  Nat.findGreatest Nat.Prime (p - 1)

/-- `A003961 n`: every prime factor is replaced by the next larger prime, exponents kept. -/
noncomputable def a003961 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, nextPrime p ^ n.factorization p

/-- `A064989 n`: every odd prime factor is replaced by the previous smaller prime, exponents
kept, and the factor `2` is dropped. -/
noncomputable def a064989 (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2), prevPrime p ^ n.factorization p

/-- `A000203 n`: the sum of the positive divisors of `n`. -/
def sigma (n : ℕ) : ℕ :=
  (Nat.divisors n).sum id

/-- `A326042 n = A064989(sigma(A003961(n)))`. -/
noncomputable def a326042 (n : ℕ) : ℕ :=
  a064989 (sigma (a003961 n))

/-- `A348737 n = 1` if `A326042(n) < n`, and `0` otherwise. -/
noncomputable def a348737 (n : ℕ) : ℕ :=
  if a326042 n < n then 1 else 0

/-- `A353638 n = 1` if `n` is odd and `A064989(sigma(n)) < A064989(n)`, and `0` otherwise. -/
noncomputable def a353638 (n : ℕ) : ℕ :=
  if n % 2 = 1 ∧ a064989 (sigma n) < a064989 n then 1 else 0

/-- `A353639 n = 1` if `n` is odd and `A064989(sigma(n)) > A064989(n)`, and `0` otherwise. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n % 2 = 1 ∧ a064989 (sigma n) > a064989 n then 1 else 0

/-- Karttunen's conjecture, for `n > 1`:
`a(n) = A000035(n) * (1 - A348737(A064989(n))) = A000035(n) - A353638(n)`. -/
theorem main : ∀ n : ℕ, 1 < n →
    (a n : ℤ) = ((n % 2 : ℕ) : ℤ) * (1 - (a348737 (a064989 n) : ℤ)) ∧
    (a n : ℤ) = ((n % 2 : ℕ) : ℤ) - (a353638 n : ℤ) := by
  sorry

end OMA.S_oeis_a353639
