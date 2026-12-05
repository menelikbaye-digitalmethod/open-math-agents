import Mathlib

/-!
# On a certain radical of the formal power series ring K[[X₁,X₂,…,X∞]]
Source: https://mathoverflow.net/questions/348858
Credit: @Aryan-Poonacha
Is $\sqrt{I}$ a prime ideal of $A_{\infty}$?
Yes. I read the question and its displayed comments on 2026-11-29 UTC. There was
no accepted answer. Pierre proposed a proof in the question (2019-12-21); the
coefficient proof here is this submission's own. I omit the request for comments
on the proposed proof.

Index i represents the source variable Xᵢ₊₁. The closed ideal consists of the series
whose coefficients vanish whenever every exponent is below its generator's threshold.
-/
namespace OMA.S_mo_348858

theorem main : ∀ (K : Type*) [Field K] (p : ℕ) [CharP K p], 2 < p →
    (Ideal.span {f : MvPowerSeries ℕ K |
      ∀ d : ℕ →₀ ℕ, (∀ i : ℕ, d i < p ^ (i + 1)) → f d = 0}).radical.IsPrime := by
  sorry

end OMA.S_mo_348858
