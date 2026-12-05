import Mathlib

/-!
# A Jensen-type inequality for the self-convolution of the prime counting function

Status: open conjecture (Orges Leka, MathOverflow, January 2022, question Q3 of the post).

Source: https://mathoverflow.net/questions/413272
Credit: @ivillar

Let `π` be the prime counting function and put `π*(n) = ∑_{k=0}^{n} π(k) π(n - k)`.

Conjecture (Q3). Suppose `x_1, …, x_n` are natural numbers whose arithmetic mean is also a
natural number. Then
`(1/n) ∑_{i=1}^{n} π*(x_i) ≥ π*((1/n) ∑_{i=1}^{n} x_i)`.

The post also contains two open-ended requests (Q1: ideas towards showing that `b_n / b_{n+1}`
converges to a root of `∑_p t^p`; Q2: whether a formula for the `n`-th prime in terms of `π*`
can be found). They are not precise claims; `main` formalizes Q3, the one stated conjecture.

Formalization notes:
* `π` is `Nat.primeCounting` (the number of primes `≤ k`), and `piStar` is `π*`.
* The numbers are a family `x : Fin n → ℕ` with `n ≥ 1`; "the mean is a natural number `μ`" is
  `∑ i, x i = n * μ`, and the inequality is stated after multiplying by `n`.
* The `x_i` may be `0`, which only makes the statement more general.
-/

namespace OMA.S_mo_413272

/-- `π*(m) = ∑_{k=0}^{m} π(k) π(m - k)`. -/
def piStar (m : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (m + 1), Nat.primeCounting k * Nat.primeCounting (m - k)

theorem main : ∀ (n : ℕ) (x : Fin n → ℕ) (μ : ℕ), 0 < n → ∑ i, x i = n * μ →
    n * piStar μ ≤ ∑ i, piStar (x i) := by
  sorry

end OMA.S_mo_413272
