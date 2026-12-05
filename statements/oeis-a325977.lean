import Mathlib

/-!
# OEIS A325977: half of usigma(n) + sum of squarefree divisors of n, minus n

Source: https://oeis.org/A325977
Credit: Sudharsan Rajendiran

A325977(n) = (A034448(n) + A048250(n) - 2n)/2 for `n ≥ 1`, where A034448(n) is the sum of the
unitary divisors of `n` and A048250(n) is the sum of the squarefree divisors of `n`.
A363082 lists the numbers `k` that are neither squarefree nor a prime power such that `q * r > k`,
where `q = A053669(k)` is the smallest prime not dividing `k` and `r = A007947(k)` is the
squarefree kernel of `k`. Antti Karttunen conjectured (comment on A325977) that
`a(A363082(n)) ≥ 0` for all `n`, i.e. `a(k) ≥ 0` for every `k` in A363082.

Conventions: a unitary divisor of `n` is a divisor `d` with `gcd(d, n/d) = 1`. The sum
A034448(n) + A048250(n) is always even, so the integer division by 2 is exact. The kernel of `k`
is the product of its distinct prime factors. Membership in A363082 is stated directly as a
predicate on `k ≥ 1` (the index `n` of A363082 only enumerates these `k`).
-/

namespace OMA.S_oeis_a325977

/-- A034448(n): the sum of the unitary divisors of `n`. -/
def usigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter (fun d => Nat.Coprime d (n / d)), d

/-- A048250(n): the sum of the squarefree divisors of `n`. -/
def ssigma (n : ℕ) : ℕ :=
  ∑ d ∈ n.divisors.filter Squarefree, d

/-- A325977(n) = (A034448(n) + A048250(n) - 2n)/2. -/
def a (n : ℕ) : ℤ :=
  ((usigma n : ℤ) + ssigma n - 2 * n) / 2

/-- A053669(k): the smallest prime not dividing `k`. -/
noncomputable def q (k : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ¬ p ∣ k}

/-- A007947(k): the squarefree kernel of `k` (product of its distinct prime factors). -/
def rad (k : ℕ) : ℕ :=
  ∏ p ∈ k.primeFactors, p

/-- Membership in A363082: `k ≥ 1` is neither squarefree nor a prime power, and `q(k) * rad(k) > k`. -/
def InA363082 (k : ℕ) : Prop :=
  1 ≤ k ∧ ¬ Squarefree k ∧ ¬ IsPrimePow k ∧ k < q k * rad k

theorem main : ∀ k : ℕ, InA363082 k → 0 ≤ a k := by
  sorry

end OMA.S_oeis_a325977
