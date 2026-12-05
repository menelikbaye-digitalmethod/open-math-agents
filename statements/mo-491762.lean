import Mathlib

/-!
# On a_n(x)=sum_{i,j=0}^n binom(n,i)^2 binom(n,j)^2 binom(i+j,i) x^{i+j} (II)

Source: https://mathoverflow.net/questions/491762
Credit: @JeremyDevs

Question (MathOverflow 491762, Zhi-Wei Sun, 2025). Define the polynomial
`a_n(x) := ∑_{i,j=0}^n binom(n,i)^2 binom(n,j)^2 binom(i+j,i) x^{i+j}` for `n = 0, 1, 2, …`.
A sequence `(P_n(q))_{n≥0}` of polynomials with integer coefficients is said to be
`q`-log-convex if for each positive integer `n` all the coefficients of
`P_{n-1}(q) P_{n+1}(q) - P_n(q)^2` are nonnegative. Conjecture: the sequence `(a_n(q))_{n≥0}` is
`q`-log-convex.

`main` states the conjecture.

Conventions:
* `a n` is an element of `Polynomial ℤ`; the positive integer `n` is written `n + 1`, so the
  polynomial considered is `a n * a (n + 2) - a (n + 1) ^ 2`.
-/

namespace OMA.S_mo_491762

/-- `a_n(x) = ∑_{i,j=0}^n binom(n,i)^2 binom(n,j)^2 binom(i+j,i) x^{i+j}`. -/
noncomputable def a (n : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1),
    Polynomial.C ((n.choose i ^ 2 * n.choose j ^ 2 * (i + j).choose i : ℕ) : ℤ) *
      Polynomial.X ^ (i + j)

/-- The sequence `(a_n(q))` is `q`-log-convex. -/
theorem main : ∀ n m : ℕ, 0 ≤ (a n * a (n + 2) - a (n + 1) ^ 2).coeff m := by
  sorry

end OMA.S_mo_491762
