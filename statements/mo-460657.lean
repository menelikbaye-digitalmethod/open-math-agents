import Mathlib

/-!
# MathOverflow 460657: does an almost complex structure on `S^n` induce a cross product?

Source: https://mathoverflow.net/questions/460657

A *cross product* on `ℝ^m` is a skew-symmetric bilinear map `×` with
`⟪a × b, a⟫ = 0` and `‖a × b‖² = ‖a‖²‖b‖² - ⟪a, b⟫²`.
The question asks: given an almost complex structure `J` on `S^n`, does `J` induce a
cross product on `ℝ^(n+1)`? That is, can the formula of a cross product be written in
terms of `J : T S^n → T S^n`? The natural formula (see the comments on the question) is
`a × b = ‖a‖ • J_(a/‖a‖) (b - projection of b onto a)`.

Translation choices.
* `S^n` is the unit sphere in `E n = EuclideanSpace ℝ (Fin (n+1))`, and the tangent space
  at `x` is the orthogonal complement of `x`. An almost complex structure is a smooth
  field `x ↦ J x` of linear maps such that, for each `x` on the sphere, `J x` maps the
  tangent space at `x` to itself and squares to `-1` there. We model the smooth field as
  a smooth map `J : E n → (E n →L[ℝ] E n)` on the whole ambient space. Only its values
  on tangent vectors at points of the sphere matter. Every smooth section of `End(T S^n)`
  extends to such an ambient map, so this covers every almost complex structure.
  No compatibility with the metric is assumed, matching the question.
* "`J` induces a cross product" is stated as: some cross product `×` on `ℝ^(n+1)`
  satisfies `x × v = J x v` for every unit vector `x` and every `v ⟂ x`.
  By skew-symmetry and bilinearity, such a cross product is the one given by the
  formula above. So this is equivalent to that formula defining a cross product.
-/

namespace OMA.S_mo_460657

open scoped InnerProductSpace

/-- The ambient space `ℝ^(n+1)` that contains the sphere `S^n`. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin (n + 1))

/-- A cross product on a real inner product space: a skew-symmetric bilinear map with
`⟪a × b, a⟫ = 0` and `‖a × b‖² = ‖a‖²‖b‖² - ⟪a, b⟫²`. -/
def IsCrossProduct {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (c : V →ₗ[ℝ] V →ₗ[ℝ] V) : Prop :=
  (∀ a b, c a b = -c b a) ∧
  (∀ a b, ⟪c a b, a⟫_ℝ = 0) ∧
  (∀ a b, ‖c a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫_ℝ ^ 2)

/-- `J` is an almost complex structure on the unit sphere `S^n ⊆ ℝ^(n+1)`: at every point
`x` of the sphere, `J x` maps the tangent space `x^⊥` into itself and squares to `-1`
on it. -/
def IsAlmostComplexOnSphere (n : ℕ) (J : E n → (E n →L[ℝ] E n)) : Prop :=
  ∀ x ∈ Metric.sphere (0 : E n) 1, ∀ v : E n, ⟪x, v⟫_ℝ = 0 →
    ⟪x, J x v⟫_ℝ = 0 ∧ J x (J x v) = -v

/-- The question, stated as a yes/no claim: every smooth almost complex structure `J` on
`S^n` (for any `n`) induces a cross product `×` on `ℝ^(n+1)`, with `x × v = J x v` for
unit `x` and tangent `v ⟂ x`. -/
theorem main : ∀ (n : ℕ) (J : E n → (E n →L[ℝ] E n)),
    ContDiff ℝ (⊤ : ℕ∞) J → IsAlmostComplexOnSphere n J →
    ∃ c : E n →ₗ[ℝ] E n →ₗ[ℝ] E n, IsCrossProduct c ∧
      ∀ x ∈ Metric.sphere (0 : E n) 1, ∀ v : E n, ⟪x, v⟫_ℝ = 0 → c x v = J x v := by
  sorry

end OMA.S_mo_460657
