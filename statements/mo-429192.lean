import Mathlib

/-!
# On the equation zeta(s) = F(s) + F(s+1)

Source: https://mathoverflow.net/questions/429192
Credit: @zarnab222-dev

The source defines the Dirichlet series F(s) = sum over n >= 1 of 1 / ((n+1) n^(s-1)), convergent
for Re(s) > 1, and asserts that zeta(s) = F(s) + F(s+1), and that F has the special values
F(n) = (-1)^n + sum over k = 2, ..., n-1 of (-1)^(n+k+1) zeta(k) for integers n >= 2
(so F(2) = 1, F(3) = -1 + zeta(2), ...). This states both: the identity on the half-plane
Re(s) > 1, where both series converge (the source's analytic continuation of F is not used),
and the special values at every integer n >= 2. The sum is indexed from 0, the term n standing for the source's n + 1, so the term is
1 / ((n + 2) (n + 1)^(s - 1)) with the complex power cpow; zeta is Mathlib's riemannZeta.
-/

namespace OMA.S_mo_429192

/-- The Dirichlet series F(s) of the source (for Re s > 1). -/
noncomputable def F (s : ℂ) : ℂ :=
  ∑' n : ℕ, 1 / (((n : ℂ) + 2) * ((n : ℂ) + 1) ^ (s - 1))

theorem main : (∀ s : ℂ, 1 < s.re → riemannZeta s = F s + F (s + 1)) ∧
    (∀ n : ℕ, 2 ≤ n → F n = (-1) ^ n +
      ∑ k ∈ Finset.Ico 2 n, (-1) ^ (n + k + 1) * riemannZeta k) := by
  sorry

end OMA.S_mo_429192
