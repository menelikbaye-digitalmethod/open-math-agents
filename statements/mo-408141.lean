import Mathlib

/-!
# Approximation for the $n$th nontrivial zero of $\zeta(s)$

Source: https://mathoverflow.net/questions/408141
Credit: @myonlinecode1988

For a positive integer `n`, let `t_n = Im ρ_n / (2π)`, where `ρ_n` is the `n`th nontrivial zero
of the Riemann zeta function in the upper half plane. The zeros are listed by increasing imaginary
part and counted with multiplicity, and zeros off the critical line are included.
The poser (Jesse Elliott) observes that
`t_n ~ (n - 11/8) / W((n - 11/8)/e)`, where `W` is the Lambert `W` function, and asks for a good
`O` bound on the error. The source says:

> I suspect that one ought to be able to prove that ... `= O_t((log n)^t)` for all `t > 1`,
> and in fact it might even be true that ... `= O_t((log n)^t)` for all `t > -1/2`.

This file states the second, stronger speculation: for every real `t > -1/2`,
`t_n - (n - 11/8) / W((n - 11/8)/e) = O((log n)^t)` as `n → ∞`.
The first claim (`t > 1`) is not formalized. It follows from the classical unconditional bound
`S(T) = O(log T)`, which even gives `O(1)`. The source's open-ended question about the infimum of
the admissible exponents is not formalized either.

Conventions:
* `zeroCount T` is the number of zeros `ρ` of `riemannZeta` with `0 < Im ρ ≤ T`, counted with
  multiplicity (`analyticOrderNatAt`). Every zero with positive imaginary part is nontrivial, and
  only finitely many lie below any height `T`, so the `finsum` is a genuine finite sum.
* `ordinate n = sInf {T | n ≤ zeroCount T}` is `Im ρ_n` for `n ≥ 1`. This is the `n`th ordinate
  counted with multiplicity, and ties in the imaginary part are counted correctly.
* `lambertW x` is the principal branch: for `x ≥ -1/e` it is the unique `w ≥ -1` with
  `w * exp w = x`, written as `sSup {w | -1 ≤ w ∧ w * exp w ≤ x}`. The arguments
  `(n - 11/8)/e` with `n ≥ 1` are all `≥ -1/e`.
-/

namespace OMA.S_mo_408141

open Filter Asymptotics

/-- The number of zeros `ρ` of `ζ` with `0 < Im ρ ≤ T`, counted with multiplicity. -/
noncomputable def zeroCount (T : ℝ) : ℕ :=
  ∑ᶠ (ρ : ℂ) (_ : riemannZeta ρ = 0 ∧ 0 < ρ.im ∧ ρ.im ≤ T), analyticOrderNatAt riemannZeta ρ

/-- `Im ρ_n`: the imaginary part of the `n`th nontrivial zero of `ζ` in the upper half plane,
ordered by imaginary part and counted with multiplicity (meaningful for `n ≥ 1`). -/
noncomputable def ordinate (n : ℕ) : ℝ :=
  sInf {T : ℝ | n ≤ zeroCount T}

/-- `t_n = Im ρ_n / (2π)`. -/
noncomputable def t (n : ℕ) : ℝ :=
  ordinate n / (2 * Real.pi)

/-- The principal branch `W₀` of the Lambert `W` function on `[-1/e, ∞)`. -/
noncomputable def lambertW (x : ℝ) : ℝ :=
  sSup {w : ℝ | -1 ≤ w ∧ w * Real.exp w ≤ x}

/-- The poser's speculation: for every real `s > -1/2`,
`t_n - (n - 11/8) / W((n - 11/8)/e) = O((log n)^s)` as `n → ∞`. -/
theorem main :
    ∀ s : ℝ, -1 / 2 < s →
      (fun n : ℕ => t n - ((n : ℝ) - 11 / 8) / lambertW (((n : ℝ) - 11 / 8) / Real.exp 1))
        =O[atTop] (fun n : ℕ => Real.log (n : ℝ) ^ s) := by
  sorry

end OMA.S_mo_408141
