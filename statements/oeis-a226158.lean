import Mathlib

/-!
# A226158: a(n) = 2*n*(2^n - 1)*zeta(1-n) where in the case n=0 the limit is understood, zeta(s) the Riemann zeta function.

Source: https://oeis.org/A226158
Credit: @timlantin (AI-assisted: drafted with Claude Code)

## Problem statement

The OEIS entry A226158 (Peter Luschny, Jun 28 2013; offset 0) is defined by its name,

> a(n) = 2*n*(2^n - 1)*zeta(1-n) where in the case n=0 the limit is understood, zeta(s) the
> Riemann zeta function.

(the signed Genocchi numbers 0, -1, -1, 0, 1, 0, -3, 0, 17, ...; e.g.f. -2*x/(1+exp(-x))).
Its formula section contains:

> G.f.: conjecture: -x/Q(0), where Q(k) = 1 - x*(k+1)/(1 + x*(k+1)/(1 - x*(k+1)/(1 + x*(k+1)/Q(k+1) )));
> (continued fraction). - Sergei N. Gladkovskii, Nov 23 2013

## Conventions

* `a n` is the primary definition of the entry, read literally with Mathlib's `riemannZeta`, as a
  complex number. At `n = 0` the entry asks for the limit of `2*s*(2^s - 1)*zeta(1-s)` as `s → 0`.
  That limit is `0` (`zeta(1-s)` has a simple pole with residue `-1` at `s = 0`, and
  `2*s*(2^s - 1)` has a double zero there), in agreement with the data `a(0) = 0`; so `a 0 = 0`.
  For `n ≥ 1` this is `a(n) = 2*(1 - 2^n)*Bernoulli(n, 1)` (formula of Peter Luschny in the entry).
* The generating function is the ordinary one, a formal power series in `x` (the entry's example
  line reads `G.f. = - x - x^2 + x^4 - 3*x^6 + ...`).
* The infinite continued fraction is read in the standard way, as the `x`-adic limit of its
  truncations. `Qt d k` is the power series over `ℚ` obtained from the recursion for `Q(k)` when
  it is unfolded `d` times and the innermost `Q(k + d)` is replaced by `1`; so `Qt N 0` is the
  `N`-th truncation of `Q(0)`. All the divisions are divisions by power series with constant
  coefficient `1`, written with the inverse of `PowerSeries ℚ`.
* The claim that the g.f. is `-x/Q(0)` is the statement that the coefficient of `x^n` in `-x/Q_N(0)` is `a(n)`
  for every `N ≥ n`: every coefficient of the truncations is eventually constant, with an
  explicit threshold, and its eventual value is `a(n)`. (The coefficient of `x^n` in fact
  stabilises as soon as `4*N + 1 ≥ n`; the weaker threshold `N ≥ n` is enough to pin down the
  limit and keeps the statement simple.) The value in `ℚ` is compared with `a n` in `ℂ`.
-/

namespace OMA.S_oeis_a226158

open PowerSeries

/-- `Qt d k`: the tail `Q(k)` of the continued fraction, unfolded `d` times, with `Q(k + d)`
replaced by `1`. -/
noncomputable def Qt : ℕ → ℕ → PowerSeries ℚ
  | 0, _ => 1
  | d + 1, k =>
      1 - C ((k : ℚ) + 1) * X *
        (1 + C ((k : ℚ) + 1) * X *
          (1 - C ((k : ℚ) + 1) * X *
            (1 + C ((k : ℚ) + 1) * X * (Qt d (k + 1))⁻¹)⁻¹)⁻¹)⁻¹

/-- `a(n) = 2*n*(2^n - 1)*zeta(1-n)`, with the limit value `0` at `n = 0`. -/
noncomputable def a (n : ℕ) : ℂ :=
  if n = 0 then 0 else 2 * (n : ℂ) * (2 ^ n - 1) * riemannZeta (1 - (n : ℂ))

/-- Gladkovskii's conjecture: the ordinary generating function of A226158 is `-x/Q(0)`. -/
theorem main : ∀ n N : ℕ, n ≤ N →
    ((coeff n (-(X : PowerSeries ℚ) * (Qt N 0)⁻¹) : ℚ) : ℂ) = a n := by
  sorry

end OMA.S_oeis_a226158
