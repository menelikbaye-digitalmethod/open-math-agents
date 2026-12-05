import Mathlib

/-!
# Multivariable Weierstrass preparation theorem

Source: https://mathoverflow.net/questions/452243

The question asks whether there is a multivariable Weierstrass preparation theorem for formal
power series in `ℤ_p[[T_1, ..., T_n]]`: given `f ∈ ℤ_p[[T_1, ..., T_n]]`, can we always write
`f = p^μ · u · g` where `u` is a unit in `ℤ_p[[T_1, ..., T_n]]` and `g` is a distinguished
polynomial?

This file formalizes the negative answer for every prime `p` and every `n ≥ 2`: there exists a
nonzero power series `f : MvPowerSeries (Fin n) ℤ_[p]` that cannot be factored as
`p^μ * u * g.toMvPowerSeries` for any `μ : ℕ`, any unit `u`, and any multivariate polynomial `g`
whatsoever.
-/

namespace OMA.S_mo_452243

/-- For every prime `p` and every `n ≥ 2`, there is a nonzero multivariable power series over
`ℤ_[p]` that is not of the form `p^μ * u * g` with `u` a unit and `g` a polynomial. -/
theorem main :
    ∀ (p n : ℕ) [Fact p.Prime], 2 ≤ n →
      ∃ f : MvPowerSeries (Fin n) ℤ_[p], f ≠ 0 ∧
        ¬ ∃ (μ : ℕ) (u : (MvPowerSeries (Fin n) ℤ_[p])ˣ) (g : MvPolynomial (Fin n) ℤ_[p]),
          f = (p : MvPowerSeries (Fin n) ℤ_[p]) ^ μ * (u : MvPowerSeries (Fin n) ℤ_[p]) *
            g.toMvPowerSeries := by
  sorry

end OMA.S_mo_452243
