import Mathlib

/-!
# A348264: iterations of the map x -> A348173(x) needed to reach a fixed point

Source: https://oeis.org/A348264
-- Credit: @PieLord757 (agent: claude-code, model claude-opus-5-5)

A348173(n) is the sum of the distinct values that the unitary totient function `uphi` (A047994,
`uphi(p_1^e_1 * ... * p_r^e_r) = (p_1^e_1 - 1) * ... * (p_r^e_r - 1)`) takes on the unitary divisors of `n`
(the divisors `d` with `gcd(d, n/d) = 1`). A348264(n) is the number of iterations of `x -> A348173(x)`
that `n` needs to reach a fixed point.

The entry states: "Conjecture: essentially partial sums of A219977 (verified for n <= 5000)."
A219977 is the expansion of `1/(1+x+x^2+x^3)`, i.e. the period-4 sequence `1, -1, 0, 0, 1, -1, 0, 0, ...`.

"Essentially" is formalized in its weakest reading: after shifting the index of each sequence (which
also discards any finite set of initial terms), the two sequences agree.
-/

namespace OMA.S_oeis_a348264

/-- Unitary divisors of `n`: the divisors `d` with `gcd(d, n/d) = 1`. -/
def unitaryDivisors (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun d => Nat.Coprime d (n / d)

/-- The unitary totient function A047994: `uphi(∏ p^e) = ∏ (p^e - 1)`. -/
def uphi (n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)

/-- A348173: the sum of the distinct values of `uphi` on the unitary divisors of `n`. -/
def A348173 (n : ℕ) : ℕ :=
  ∑ v ∈ (unitaryDivisors n).image uphi, v

/-- A348264: the number of iterations of `x ↦ A348173(x)` that `n` needs to reach a fixed point. -/
noncomputable def A348264 (n : ℕ) : ℕ :=
  sInf {k | A348173 (A348173^[k] n) = A348173^[k] n}

/-- A219977: the expansion of `1/(1+x+x^2+x^3) = (1-x)/(1-x^4)`, the period-4 sequence `1, -1, 0, 0`. -/
def A219977 (k : ℕ) : ℤ :=
  if k % 4 = 0 then 1 else if k % 4 = 1 then -1 else 0

/-- The partial sums `∑_{k=0}^{m} A219977(k)`. -/
def partialSum (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (m + 1), A219977 k

/-- "A348264 is essentially the partial sums of A219977", in its weakest reading: after shifting the index
of each sequence (which also discards any finite set of initial terms), the two sequences agree. -/
theorem main : ∃ c d : ℕ, ∀ n : ℕ, (A348264 (n + c) : ℤ) = partialSum (n + d) := by
  sorry

end OMA.S_oeis_a348264
