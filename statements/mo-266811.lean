import Mathlib

/-!
# Extending a positive linear functional on the vector space of ternary quartics to the integral against a Borel probability measure on $x^4+y^4+z^4=1$

Source: https://mathoverflow.net/questions/266811
Credit: @vivanpoddar

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

The question: let `T` be a linear functional on the real vector space `ℝ[x, y, z]_4` of ternary
quartics (homogeneous polynomials of degree 4 in `x`, `y`, `z`). Suppose `T(g) > 0` whenever
`0 ≠ g ∈ ℝ[x, y, z]_4` is nonnegative on `ℝ³`, and `T(x⁴ + y⁴ + z⁴) = 1`. Does there exist a
Borel probability measure `μ` on the hypersurface `X : x⁴ + y⁴ + z⁴ = 1` such that
`∫_X g dμ = T(g)` for every ternary quartic `g`?

Formalization notes:
* `x, y, z` are the variables `X 0, X 1, X 2` of `MvPolynomial (Fin 3) ℝ`, and `ℝ[x, y, z]_4` is
  Mathlib's `homogeneousSubmodule (Fin 3) ℝ 4` (homogeneous of degree 4, including `0`).
* A point of `ℝ³` is `p : Fin 3 → ℝ`; `g` is evaluated at `p` with `MvPolynomial.eval p`.
* A Borel probability measure on `X` is encoded as a probability measure `μ` on `ℝ³` (whose
  σ-algebra is the Borel one) carried by `X`, i.e. `μ Xᶜ = 0`. Since `X` is closed, this is the
  same as a Borel probability measure on `X` pushed forward to `ℝ³`, and `∫_X g dμ` is
  `∫ p, g(p) ∂μ`. (`X` is compact, so every quartic is integrable against such `μ`.)
* The normalization `T(x⁴ + y⁴ + z⁴) = 1` is stated for the element of `ℝ[x, y, z]_4` whose
  underlying polynomial is `x⁴ + y⁴ + z⁴`.
* The question is asked as "does there exist"; `main` states the affirmative answer. A disproof
  (the negation) exhibits a strictly positive normalized functional with no representing measure.
-/

namespace OMA.S_mo_266811

open MeasureTheory MvPolynomial

/-- The space `ℝ[x, y, z]_4` of ternary quartics. -/
abbrev Quartic : Submodule ℝ (MvPolynomial (Fin 3) ℝ) := homogeneousSubmodule (Fin 3) ℝ 4

/-- The hypersurface `x⁴ + y⁴ + z⁴ = 1` in `ℝ³`. -/
def fermatQuartic : Set (Fin 3 → ℝ) := {p | p 0 ^ 4 + p 1 ^ 4 + p 2 ^ 4 = 1}

theorem main :
    ∀ T : Quartic →ₗ[ℝ] ℝ,
      (∀ g : Quartic, g ≠ 0 →
        (∀ p : Fin 3 → ℝ, 0 ≤ eval p (g : MvPolynomial (Fin 3) ℝ)) → 0 < T g) →
      (∀ g : Quartic, (g : MvPolynomial (Fin 3) ℝ) = X 0 ^ 4 + X 1 ^ 4 + X 2 ^ 4 → T g = 1) →
      ∃ μ : Measure (Fin 3 → ℝ), IsProbabilityMeasure μ ∧ μ fermatQuarticᶜ = 0 ∧
        ∀ g : Quartic, ∫ p, eval p (g : MvPolynomial (Fin 3) ℝ) ∂μ = T g := by
  sorry

end OMA.S_mo_266811
