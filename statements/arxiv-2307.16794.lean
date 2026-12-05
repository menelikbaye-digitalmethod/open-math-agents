import Mathlib

/-!
# The first two elementary functions on a virtual alphabet

Pavel Galashin and Thomas Lam, *Monotone links in DAHA and EHA*,
Example 2.12, the symmetric-function identities preceding (2.28) and (2.29).
https://arxiv.org/abs/2307.16794

For the finite alphabet X with letters xᵢ, the plethystic elementary
generating function at X(1 − t⁻¹) has factors (1 + xᵢ z)/(1 + t⁻¹ xᵢ z).
The degree-one and degree-two coefficients, after multiplying by the
respective powers of −t, give the published expansions in power sums.
-/

namespace OMA.S_arxiv_2307_16794

open scoped BigOperators

noncomputable def virtualLetter (t x : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun n =>
    if n = 0 then 1 else (1 - t⁻¹) * x * (-(t⁻¹ * x)) ^ (n - 1)

theorem main : ∀ {N : ℕ}, 1 ≤ N → ∀ (t : ℂ), t ≠ 0 → ∀ x : Fin N → ℂ,
    let e := ∏ i, virtualLetter t (x i)
    let p₁ := ∑ i, x i
    let p₂ := ∑ i, x i ^ 2
    (-t) * PowerSeries.coeff 1 e = (1 - t) * p₁ ∧
      (-t) ^ 2 * PowerSeries.coeff 2 e =
        (1 - t ^ 2) * p₂ / 2 + (1 - t) ^ 2 * p₁ ^ 2 / 2 := by
  sorry

end OMA.S_arxiv_2307_16794
