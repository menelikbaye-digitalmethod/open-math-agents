import Mathlib

/-!
# Iterating the partial-sum map on exponent vectors of monomials

Source: https://arxiv.org/abs/2403.09497, Proposition 3.4 (Vittoria Bonanzinga and Shalom Eliahou,
"On the Gotzmann threshold of monomials")

Let S_n be the set of monomials in x_1, ..., x_n and let sigma_n : S_n → S_n send the monomial
with exponents (a_1, ..., a_n) to the monomial whose i-th exponent is a_1 + ... + a_i
(Notation 3.1 of the paper). Proposition 3.4 computes the iterates of sigma_n: for every t ≥ 1,
the i-th exponent of sigma_n^t(u) is the sum over j ≤ i of a_j * C(t - 1 + i - j, t - 1).

Modelling notes. A monomial of S_n is identified with its exponent vector `Fin n → ℕ`, so the
variables are indexed by 0, ..., n - 1 instead of 1, ..., n; only the differences i - j of indices
enter the formula, so this shift is harmless. Equality of monomials is equality of all exponents.
In the sum, j ranges over `Finset.Iic i`, so the natural subtraction `(i : ℕ) - (j : ℕ)` is exact.
This is the paper's own proposition about its main computational tool; the conjecture discussed
in the paper on Gotzmann thresholds is not what is stated here.
-/

namespace OMA.S_arxiv_2403_09497

/-- The map sigma_n of Notation 3.1 on exponent vectors: the i-th exponent of the image is the
sum of the exponents a_j with j ≤ i. -/
def sigma (n : ℕ) (a : Fin n → ℕ) : Fin n → ℕ :=
  fun i => ∑ j ∈ Finset.Iic i, a j

theorem main : ∀ (n : ℕ) (a : Fin n → ℕ) (t : ℕ), 1 ≤ t → ∀ i : Fin n,
    ((sigma n)^[t] a) i =
      ∑ j ∈ Finset.Iic i, a j * Nat.choose (t - 1 + ((i : ℕ) - (j : ℕ))) (t - 1) := by
  sorry

end OMA.S_arxiv_2403_09497
