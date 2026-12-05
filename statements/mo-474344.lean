import Mathlib

/-!
# interchange of integrals and semigroup without the semigroup being an integral operator

Source: https://mathoverflow.net/questions/474344 (Ilovemath, 2 July 2024)
Credit: @sobrien032

“My question is, can we remove the semigroup from within the integral? Apparently this needs to be done in the penultimate step
$$\int_0^s T(t)T(s - \sigma) f(\sigma) d\sigma = T(t) \int_0^s T(s - \sigma) f(\sigma) d\sigma. $$
When the semigroup is an integral operator this is a consequence of Fubinni's Theorem, but in this abstract context is this true?”

`main` states the interchange and the resulting shifted Duhamel identity displayed in the question.

Conventions:
* The Duhamel formula and the question about bounded linear maps specify the linear setting.
  `X` is a real or complex Banach space, with `RCLike` for its scalar field and the
  compatible real action for Bochner integration and differentiation in time.
* `LinearPMap` represents the possibly unbounded linear operator `A` on its submodule domain.
  Accretivity is the norm inequality for `I + λA` on that domain. The range condition
  requires surjectivity onto `X` for every `λ > 0`. The generator graph is given by the
  right derivative at zero and equals the graph of `-A` on exactly `A.domain`.
* `T` is a strongly continuous contraction semigroup of continuous linear maps for
  nonnegative real times. Its extension to `ℝ` encodes time subtraction in the integrands.
  All time arguments used on the intervals of integration are nonnegative.
* The integrals are Bochner interval integrals against Lebesgue measure. Integrability
  on `[0,s]` is assumed for the interchange. The shifted identity uses the original
  Duhamel formula with integrability for `0 ≤ r ≤ t + s`, so it applies up to any
  time within the solution's lifespan. The functions `f` and `u` are represented by
  real-domain extensions, whose values outside the relevant time interval are immaterial.
* The question's request for a reference and its motivation about maximal continuation are
  prose context. Jochen Glueck's comment cites Engel and Nagel, Proposition C.4, for the
  bounded-linear-map interchange used here.
-/

namespace OMA.S_mo_474344

open MeasureTheory

/-- Accretivity and the full resolvent range condition for a partial linear operator. -/
def IsMAccretive {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] (A : X →ₗ.[𝕜] X) : Prop :=
  ∀ c : ℝ, 0 < c →
    (∀ x : A.domain, ‖(x : X)‖ ≤ ‖(x : X) + c • A x‖) ∧
    (∀ y : X, ∃ x : A.domain, (x : X) + c • A x = y)

/-- The strongly continuous contraction semigroup with generator `-A`. -/
structure IsGeneratedContractionSemigroup {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedSpace ℝ X]
    (A : X →ₗ.[𝕜] X) (T : ℝ → X →L[𝕜] X) : Prop where
  dense_domain : Dense (A.domain : Set X)
  mAccretive : IsMAccretive A
  zero_apply : ∀ x : X, T 0 x = x
  add_apply : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ x : X, T (a + b) x = T a (T b x)
  contractive : ∀ r : ℝ, 0 ≤ r → ∀ x : X, ‖T r x‖ ≤ ‖x‖
  strongly_continuous : ∀ x : X, ContinuousOn (fun r : ℝ => T r x) (Set.Ici 0)
  generator : ∀ x y : X,
    HasDerivWithinAt (fun r : ℝ => T r x) y (Set.Ici 0) 0 ↔
      ∃ z : A.domain, (z : X) = x ∧ -(A z) = y

theorem main : ∀ (𝕜 X : Type*) [RCLike 𝕜] [NormedAddCommGroup X] [CompleteSpace X]
    [NormedSpace 𝕜 X] [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X]
    (A : X →ₗ.[𝕜] X) (T : ℝ → X →L[𝕜] X), IsGeneratedContractionSemigroup A T →
    ∀ (f : ℝ → X) (s t : ℝ), 0 ≤ s → 0 ≤ t →
      IntervalIntegrable (fun σ => T (s - σ) (f σ)) volume 0 s →
      ((∫ σ in 0..s, T t (T (s - σ) (f σ))) = T t (∫ σ in 0..s, T (s - σ) (f σ))) ∧
      (∀ u : ℝ → X, (∀ r ∈ Set.Icc 0 (t + s),
        IntervalIntegrable (fun σ => T (r - σ) (f σ)) volume 0 r ∧
          u r = T r (u 0) + ∫ σ in 0..r, T (r - σ) (f σ)) →
        u (t + s) = T t (u s) + ∫ σ in 0..t, T (t - σ) (f (s + σ))) := by
  sorry

end OMA.S_mo_474344
