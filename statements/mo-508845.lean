import Mathlib

/-!
# More conjectural formulas for Riemann's zeta function (IV)

Source: https://mathoverflow.net/questions/508845
Credit: @journeyseeker29-dotcom

Question (MathOverflow 508845, Zhi-Wei Sun, 2026). Sun's 2023 formula (MO 456443, proved by
Kam Cheong Au) is
  `∑_{k≥1} (145k²-104k+18) / ((2k-1) k³ C(2k,k) C(3k,k)²) = π²/3`.
For `x > 1/2` let `S(x)` be the Gamma-function interpolation of the summand, so that
`S(k) = (145k²-104k+18) / ((2k-1) k³ C(2k,k) C(3k,k)²)` for every positive integer `k`.
Conjecture: for the derivatives of `S`,
  (1) `∑_{k≥1} S'(k)     = -16 ζ(3)`
  (2) `∑_{k≥1} S''(k)    = 107 ζ(4)`
  (3) `∑_{k≥1} S⁽³⁾(k)   = 20 (4π² ζ(3) - 81 ζ(5))`
  (4) `∑_{k≥1} S⁽⁴⁾(k)   = 21 (415 ζ(6) - 128 ζ(3)²)`
  (5) `(1/30)  ∑_{k≥1} S⁽⁵⁾(k) = 5400 ζ(2)ζ(5) + 272 ζ(3)ζ(4) - 10761 ζ(7)`
  (6) `(2/15)  ∑_{k≥1} S⁽⁶⁾(k) = 90665 ζ(8) - 138240 ζ(3)ζ(5) + 44928 ζ(5,3) + 53760 ζ(2)ζ(3)²`
  (7) `(1/420) ∑_{k≥1} S⁽⁷⁾(k) = 161415 ζ(2)ζ(7) + 2340 ζ(3)ζ(6) + 13770 ζ(4)ζ(5)
                                  - 6272 ζ(3)³ - 284755 ζ(9)`
where `ζ(5,3) = ∑_{k₁>k₂>0} 1/(k₁⁵ k₂³)`.

`main` states all seven identities, each as `HasSum` (the series converges to the stated value).

Conventions and one correction of the source:
* The post writes `S(x) = 2(145x²-104x+18) Γ(2x) Γ(x)⁴ / (9 Γ(3x)²)`, but with `Γ(2x)` this
  equals `(2k-1)` times the summand at `x = k` (e.g. `S(2)` would be `3×` the summand), contradicting
  the post's own statement `S(k) = (145k²-104k+18)/((2k-1)k³C(2k,k)C(3k,k)²)`. The intended
  function, matching that identity and the domain `x > 1/2`, has `Γ(2x-1)` in place of `Γ(2x)`:
  `S(x) = 2(145x²-104x+18) Γ(2x-1) Γ(x)⁴ / (9 Γ(3x)²)`. This is the definition used below.
  (Checked numerically to 15 significant digits: with `Γ(2x-1)` the sum of `S(k)` is `π²/3` and all
  seven identities hold; with `Γ(2x)` none of them does.)
* `S⁽ʲ⁾` is `iteratedDeriv j S` for `S : ℝ → ℝ` built from `Real.Gamma`; near each integer
  `k ≥ 1` the function is real-analytic, so these are the usual derivatives.
* `ζ(n)` for an integer `n ≥ 2` is `(riemannZeta n).re`, and `ζ(5,3)` is the double series
  `∑_{n≥2} n⁻⁵ ∑_{1≤m<n} m⁻³`.
* Status note (data, not part of the statement): an answer on the MO page (April 2026) reports a
  WZ-method proof of all seven identities by Qing-Hu Hou and Zhi-Wei Sun in an arXiv preprint.
-/

namespace OMA.S_mo_508845

open Real

/-- Sun's interpolating function `S(x) = 2(145x²-104x+18) Γ(2x-1) Γ(x)⁴ / (9 Γ(3x)²)`. -/
noncomputable def S (x : ℝ) : ℝ :=
  2 * (145 * x ^ 2 - 104 * x + 18) * Real.Gamma (2 * x - 1) * Real.Gamma x ^ 4 /
    (9 * Real.Gamma (3 * x) ^ 2)

/-- `ζ(n)` as a real number. -/
noncomputable def ζ (n : ℕ) : ℝ := (riemannZeta (n : ℂ)).re

/-- The double zeta value `ζ(5,3) = ∑_{k₁>k₂>0} 1/(k₁⁵ k₂³)`. -/
noncomputable def ζ53 : ℝ :=
  ∑' n : ℕ, (1 / (n : ℝ) ^ 5) * ∑ m ∈ Finset.Ico 1 n, 1 / (m : ℝ) ^ 3

/-- Sun's seven conjectured evaluations of `∑_{k≥1} S⁽ʲ⁾(k)`, `j = 1, …, 7`. -/
theorem main :
    HasSum (fun k : ℕ => iteratedDeriv 1 S ((k : ℝ) + 1)) (-16 * ζ 3) ∧
    HasSum (fun k : ℕ => iteratedDeriv 2 S ((k : ℝ) + 1)) (107 * ζ 4) ∧
    HasSum (fun k : ℕ => iteratedDeriv 3 S ((k : ℝ) + 1))
      (20 * (4 * π ^ 2 * ζ 3 - 81 * ζ 5)) ∧
    HasSum (fun k : ℕ => iteratedDeriv 4 S ((k : ℝ) + 1))
      (21 * (415 * ζ 6 - 128 * ζ 3 ^ 2)) ∧
    HasSum (fun k : ℕ => (1 / 30 : ℝ) * iteratedDeriv 5 S ((k : ℝ) + 1))
      (5400 * ζ 2 * ζ 5 + 272 * ζ 3 * ζ 4 - 10761 * ζ 7) ∧
    HasSum (fun k : ℕ => (2 / 15 : ℝ) * iteratedDeriv 6 S ((k : ℝ) + 1))
      (90665 * ζ 8 - 138240 * ζ 3 * ζ 5 + 44928 * ζ53 + 53760 * ζ 2 * ζ 3 ^ 2) ∧
    HasSum (fun k : ℕ => (1 / 420 : ℝ) * iteratedDeriv 7 S ((k : ℝ) + 1))
      (161415 * ζ 2 * ζ 7 + 2340 * ζ 3 * ζ 6 + 13770 * ζ 4 * ζ 5
        - 6272 * ζ 3 ^ 3 - 284755 * ζ 9) := by
  sorry

end OMA.S_mo_508845
