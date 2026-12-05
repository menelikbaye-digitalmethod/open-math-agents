import Mathlib

/-!
# OEIS A398064: Hadamard's Gamma function at x = 1/4, limit formula

Source: https://oeis.org/A398064
Credit: Sudharsan Rajendiran

Hadamard's Gamma function is the entire function
`H(y) = (psi(1 - y/2) - psi((1 - y)/2)) / (2 Gamma(1 - y))`, where `psi = Gamma'/Gamma`; it
satisfies `H(n) = (n-1)!` for positive integers `n`, and A398064 is the decimal expansion of
`H(1/4) = 0.79564036...`. The entry conjectures
`H(x+1) = lim_{n -> oo} n^(x+1) * Sum_{k=0..n} (-1)^k/(n+k) * binomial(x, k)`
(with `x = -3/4` giving `H(1/4)`); replacing the upper limit `n` by infinity gives Euler's
limit for `Gamma(x+1)`.

Formalization conventions: we read the conjecture as holding for every real `x`. The displayed
formula for `H` is used at `y = x + 1` whenever `x` is not a natural number (then all Gamma and
digamma values involved are finite and `Gamma(1 - y) ≠ 0`); for `x = m` a natural number the
value is `H(m+1) = m!`, stated as a separate conjunct. `psi` is `deriv Real.Gamma / Real.Gamma`,
`binomial(x, k)` is `descPochhammer(k)(x) / k!`, and the `n = 0` term of the sequence (where
`1/(0+0)` is `0` in Lean) does not affect the limit. Checked numerically with mpmath for several
values of `x`, including `x = -3/4`.
-/

namespace OMA.S_oeis_a398064

/-- The digamma function `psi(z) = Gamma'(z)/Gamma(z)`. -/
noncomputable def psi (z : ℝ) : ℝ := deriv Real.Gamma z / Real.Gamma z

/-- Hadamard's Gamma function via `(psi(1 - y/2) - psi((1 - y)/2)) / (2 Gamma(1 - y))`, valid
away from the positive integers. -/
noncomputable def hadamardH (y : ℝ) : ℝ :=
  (psi (1 - y / 2) - psi ((1 - y) / 2)) / (2 * Real.Gamma (1 - y))

/-- The generalized binomial coefficient `binomial(x, k)` for real `x`. -/
noncomputable def gbinom (x : ℝ) (k : ℕ) : ℝ :=
  (descPochhammer ℝ k).eval x / (Nat.factorial k : ℝ)

/-- The sequence `n^(x+1) * Sum_{k=0..n} (-1)^k/(n+k) * binomial(x, k)`. -/
noncomputable def S (x : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (x + 1) * ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k / ((n : ℝ) + k) * gbinom x k

/-- The conjectured limit formula `H(x+1) = lim n^(x+1) Sum_{k=0..n} (-1)^k/(n+k) binomial(x,k)`
for all real `x` (non-integer `x` via the digamma formula, natural `x = m` with `H(m+1) = m!`). -/
theorem main :
    (∀ x : ℝ, (∀ m : ℕ, x ≠ (m : ℝ)) →
      Filter.Tendsto (S x) Filter.atTop (nhds (hadamardH (x + 1)))) ∧
    (∀ m : ℕ, Filter.Tendsto (S (m : ℝ)) Filter.atTop (nhds (Nat.factorial m : ℝ))) := by
  sorry

end OMA.S_oeis_a398064
