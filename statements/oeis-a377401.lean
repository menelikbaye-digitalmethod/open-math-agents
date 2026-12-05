import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# A377401: the numerator of `(1/n!) * Sum_{k=1..n} 1/(2k)` is A060746(n)

Source: https://oeis.org/A377401
Credit: @rickyrobinett

OEIS A377401 (offset 0) is `a(n) = denominator((1/n!) * Sum_{k=1..n} 1/(2*k))`. The entry records
(FORMULA): Conjecture: `numerator((1/n!) * Sum_{k=1..n} 1/(2*k)) = A060746(n)`.

OEIS A060746 (offset 0) is the absolute value of the numerator of the non-Euler-constant term of the
Laurent expansion of the Gamma function at `s = -n`.

Formalization notes:
* `frac n` is the rational number `(1/n!) * Sum_{k=1..n} 1/(2k)`; `Rat.num` is its reduced numerator
  (`frac 0 = 0`, whose numerator is `0`).
* The constant Laurent coefficient of `Gamma` at `-n` is the limit, as `s → 0` with `s ≠ 0`, of
  `Gamma (s - n) - (-1)^n / (n! * s)`; the principal part has residue `(-1)^n / n!`. This constant has the
  form `r - (-1)^n * γ / n!` with `γ` the Euler-Mascheroni constant: the second summand is the
  Euler-constant term, and `r` is the non-Euler-constant term. `IsNonEulerTerm n r` says exactly this.
  Fixing the Euler-constant term to be the `γ`-multiple `-(-1)^n γ / n!` (as in the standard expansion
  `Γ(s - n) = (-1)^n/n! * (1/s + H_n - γ + O(s))`) makes `r` well defined without knowing whether `γ`
  is irrational.
* `main` asserts that such a rational `r` exists (so the statement is not vacuous) and that every such
  `r` (it is unique, since limits in `ℝ` are unique) satisfies `numerator (frac n) = |numerator r|`.
-/

namespace OMA.S_oeis_a377401

open Filter Topology

/-- `(1/n!) * Sum_{k=1..n} 1/(2k)`, the rational number whose denominator is A377401(n). -/
def frac (n : ℕ) : ℚ :=
  (1 / (n.factorial : ℚ)) * ∑ k ∈ Finset.Icc 1 n, 1 / (2 * (k : ℚ))

/-- `r` is the non-Euler-constant term of the Laurent expansion of `Gamma` at `-n`: the constant
Laurent coefficient `lim_{s → 0, s ≠ 0} (Gamma (s - n) - (-1)^n / (n! * s))` equals
`r - (-1)^n * γ / n!`. -/
def IsNonEulerTerm (n : ℕ) (r : ℚ) : Prop :=
  Tendsto (fun s : ℝ => Real.Gamma (s - n) - (-1 : ℝ) ^ n / ((n.factorial : ℝ) * s))
    (𝓝[≠] 0)
    (𝓝 ((r : ℝ) - (-1 : ℝ) ^ n * Real.eulerMascheroniConstant / (n.factorial : ℝ)))

/-- OEIS A377401 conjecture: `numerator(frac n) = A060746(n)` for all `n ≥ 0`. -/
theorem main : ∀ n : ℕ,
    (∃ r : ℚ, IsNonEulerTerm n r) ∧
      ∀ r : ℚ, IsNonEulerTerm n r → (frac n).num = |r.num| := by
  sorry

end OMA.S_oeis_a377401
