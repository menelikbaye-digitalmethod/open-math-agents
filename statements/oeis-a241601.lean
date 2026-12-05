import Mathlib

/-!
# OEIS A241601: largest divisor of A246006(n) with all prime factors at least n + 2

Source: https://oeis.org/A241601
Credit: Sudharsan Rajendiran

A241601(n) (offset 0) is the largest divisor of A246006(n) whose prime factors are all `≥ n + 2`,
where A246006(2n) is the numerator of `|Bernoulli(2n)|` and A246006(2n+1) = `|Euler(2n)|`
(the data of A246006 are nonnegative, e.g. A246006(3) = `|Euler(2)|` = 1, A246006(7) = 61).
The entry states the conjectures: all terms are squarefree, and there are infinitely many `n`
such that `a(n)` is prime. We state both, as a conjunction.

Conventions: `bernoulli` is Mathlib's Bernoulli number (only even indices are used, where the
sign convention is irrelevant). The Euler numbers are defined by their exponential generating
function `sech x = 1 / cosh x`: `Euler(k) = k! * [x^k] (cosh x)⁻¹` as a formal power series over
`ℚ`; we take the natural absolute value of its numerator (it is an integer). The largest divisor
whose prime factors are all `≥ n + 2` is the maximum (`Finset.sup`) of the set of such divisors
(it always contains `1`).
-/

namespace OMA.S_oeis_a241601

/-- The exponential generating function of `cosh`: coefficient `1/k!` at even `k`, else `0`. -/
noncomputable def coshSeries : PowerSeries ℚ :=
  PowerSeries.mk fun k => if Even k then (1 / (Nat.factorial k : ℚ)) else 0

/-- The Euler number `Euler(k) = k! [x^k] sech x`. -/
noncomputable def eulerNum (k : ℕ) : ℚ :=
  (Nat.factorial k : ℚ) * PowerSeries.coeff k coshSeries⁻¹

/-- A246006(n): the numerator of `|Bernoulli(n)|` for even `n`, `|Euler(n-1)|` for odd `n`. -/
noncomputable def A246006 (n : ℕ) : ℕ :=
  if Even n then (bernoulli n).num.natAbs else (eulerNum (n - 1)).num.natAbs

/-- A241601(n): the largest divisor of A246006(n) whose prime factors are all `≥ n + 2`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Nat.divisors (A246006 n)).filter (fun d => ∀ p ∈ d.primeFactors, n + 2 ≤ p)).sup id

/-- All terms are squarefree, and infinitely many terms are prime. -/
theorem main : (∀ n : ℕ, Squarefree (a n)) ∧ Set.Infinite {n : ℕ | (a n).Prime} := by
  sorry

end OMA.S_oeis_a241601
