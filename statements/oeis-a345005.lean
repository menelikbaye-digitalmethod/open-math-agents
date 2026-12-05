import Mathlib

/-!
# OEIS A345005: odd numbers whose arithmetic derivative equals their Dedekind psi

Source: https://oeis.org/A345005
Credit: Sudharsan Rajendiran

A345005 lists the odd numbers `k` with `k' = psi(k)`, where `k'` is the arithmetic derivative
(A003415) and `psi` is the Dedekind psi function (A001615). The OEIS entry (Antti Karttunen)
conjectures that these are also exactly the odd numbers `k` with `A344998(k) = A344999(k)`.
We state: for every odd `k`, `k' = psi(k)` if and only if `A344998(k) = A344999(k)`.

Conventions (all following the OEIS definitions and PARI programs):
* `ad n = ∑_{p | n prime} v_p(n) * (n / p)` is the arithmetic derivative (`ad 0 = ad 1 = 0`).
* `psi n = ∏_{p^e ∥ n} p^(e-1) * (p + 1)` (Dedekind psi, `psi 1 = 1`).
* A003557(n) = n / rad(n); A342001(n) = A003415(n) / A003557(n) (exact division).
* A344753(n) = sum over proper divisors `d < n` of `d + [n/d squarefree] * d`.
* A344998(n) = A342001(n) * A344753(n).
* A048250(n) = sum of the squarefree divisors of `n`; A345001(n) = sigma(n) + n' - 2n (in `ℤ`).
* A344999(n) = A048250(n) * A345001(n).
-/

namespace OMA.S_oeis_a345005

/-- The arithmetic derivative A003415: `ad n = ∑_{p | n prime} v_p(n) * (n / p)`. -/
def ad (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n.factorization p * (n / p)

/-- The Dedekind psi function A001615: `psi n = ∏_{p^e ∥ n} p^(e-1) * (p + 1)`. -/
def psi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p + 1)

/-- A003557(n) = n / rad(n), where rad(n) is the product of the distinct primes dividing `n`. -/
def A003557 (n : ℕ) : ℕ :=
  n / ∏ p ∈ n.primeFactors, p

/-- A342001(n) = A003415(n) / A003557(n). -/
def A342001 (n : ℕ) : ℕ :=
  ad n / A003557 n

/-- A344753(n) = ∑_{d | n, d < n} (d + [n/d squarefree] * d). -/
def A344753 (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, (d + if Squarefree (n / d) then d else 0)

/-- A344998(n) = A342001(n) * A344753(n). -/
def A344998 (n : ℕ) : ℤ :=
  (A342001 n : ℤ) * (A344753 n : ℤ)

/-- A048250(n): the sum of the squarefree divisors of `n`. -/
def A048250 (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter Squarefree, d

/-- A345001(n) = sigma(n) + A003415(n) - 2n, as an integer. -/
def A345001 (n : ℕ) : ℤ :=
  (ArithmeticFunction.sigma 1 n : ℤ) + (ad n : ℤ) - 2 * (n : ℤ)

/-- A344999(n) = A048250(n) * A345001(n). -/
def A344999 (n : ℕ) : ℤ :=
  (A048250 n : ℤ) * A345001 n

/-- Conjecture: an odd `k` is in A345005 (`k' = psi(k)`) iff `A344998(k) = A344999(k)`. -/
theorem main : ∀ k : ℕ, Odd k → (ad k = psi k ↔ A344998 k = A344999 k) := by
  sorry

end OMA.S_oeis_a345005
