import Mathlib

/-!
# A055023 — a(n) = n / A055032(n)

Conjectured in https://oeis.org/A055023 (offset 1): `a(n) = n` if and only if `n = 1` or `n` is
a prime.

Here `A055032 n` is the denominator of

  `(1 + 1^(n-1) + 2^(n-1) + ... + (n-1)^(n-1)) / n`,

exactly as defined at https://oeis.org/A055032, whose PARI program is
`a(n) = denominator((sum(m=1, n - 1, m^(n - 1)) + 1)/n)`; the PARI program of A055023 is
`a(n) = n/denominator((sum(m=1, n - 1, m^(n - 1)) + 1)/n)`. So the statement below is the
conjecture rephrased as: this denominator is `1` exactly for `n = 1` and the primes.

By Fermat's little theorem `m^(p-1) ≡ 1 (mod p)` for a prime `p` and `1 ≤ m < p`, so the
denominator is indeed `1` for every prime; the content of the conjecture is that no composite `n`
divides `1 + ∑_{m=1}^{n-1} m^(n-1)`. The sequence is cited in R. K. Guy, Unsolved Problems in
Number Theory, A17.

The offset of A055023 is 1, which is why `main` carries the hypothesis `1 ≤ n`.
Credit: @trnorga
-/

namespace OMA.S_oeis_a055023

/-- A055032: the denominator of `(1 + ∑_{m=1}^{n-1} m^(n-1)) / n`. -/
def A055032 (n : ℕ) : ℕ :=
  (((∑ m ∈ Finset.Icc 1 (n - 1), (m : ℚ) ^ (n - 1)) + 1) / (n : ℚ)).den

/-- A055023: `n / A055032 n`, that is `n` divided by the denominator above. -/
def A055023 (n : ℕ) : ℕ := n / A055032 n

/-- The conjecture of https://oeis.org/A055023: `a(n) = n` if and only if `n = 1` or `n` is
prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (A055023 n = n ↔ n = 1 ∨ n.Prime) := by
  sorry

end OMA.S_oeis_a055023
