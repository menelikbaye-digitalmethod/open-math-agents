import Mathlib

/-!
# When checking if a harmonic function is continuous on its boundary, is a dense subset enough?

Source: https://mathoverflow.net/questions/65911
Credit: @Andyi955

Let `U` be an open connected subset of `ℂ`, let `u : U → ℝ` be harmonic and bounded on `U`, and
let `f : ∂_∞ U → ℝ` be a continuous function on the boundary `∂_∞ U` of `U` in the Riemann sphere
`ℂ ∪ {∞}`. Suppose that on a dense subset `D ⊆ ∂_∞ U`, `u` extends continuously to `f`, meaning
that for every `a ∈ D`, `lim_{z → a, z ∈ U} u(z) = f(a)`. Does it follow that `u` extends
continuously to `f` on all of `∂_∞ U`?

## Encoding

* The Riemann sphere `ℂ ∪ {∞}` is modeled by Mathlib's one-point compactification `OnePoint ℂ`,
  with `U` embedded as `OnePoint.some '' U` and `∂_∞ U` as `frontier (OnePoint.some '' U)`.
* Harmonicity on the open set `U` is Mathlib's `InnerProductSpace.HarmonicOnNhd u U`, and
  boundedness on `U` is `Bornology.IsBounded (u '' U)`.
* For `a ∈ ∂_∞ U`, the filter `Filter.comap OnePoint.some (nhdsWithin a (OnePoint.some '' U))`
  captures `z → a` with `z ∈ U` in `ℂ ∪ {∞}` (matching `nhdsWithin w U` at finite boundary points
  `a = OnePoint.some w`, and `cocompact ℂ ⊓ Filter.principal U` when `a = OnePoint.infty`).
-/

namespace OMA.S_mo_65911

/-- **MathOverflow 65911**: If `u` is bounded and harmonic on an open connected set `U ⊆ ℂ`,
`f : ∂_∞ U → ℝ` is continuous, and `u` approaches `f(a)` along `U` for all `a` in a dense subset
`D ⊆ ∂_∞ U`, does `u` approach `f(a)` along `U` for every `a ∈ ∂_∞ U`? -/
theorem main :
    ∀ (U : Set ℂ), IsOpen U → IsConnected U →
    ∀ (u : ℂ → ℝ), InnerProductSpace.HarmonicOnNhd u U → Bornology.IsBounded (u '' U) →
    ∀ (f : frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' U) → ℝ), Continuous f →
    ∀ (D : Set (frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' U))), Dense D →
      (∀ a ∈ D,
        Filter.Tendsto u
          (Filter.comap OnePoint.some
            (nhdsWithin a.1 ((OnePoint.some : ℂ → OnePoint ℂ) '' U)))
          (nhds (f a))) →
      ∀ (a : frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' U)),
        Filter.Tendsto u
          (Filter.comap OnePoint.some
            (nhdsWithin a.1 ((OnePoint.some : ℂ → OnePoint ℂ) '' U)))
          (nhds (f a)) := by
  sorry

end OMA.S_mo_65911
