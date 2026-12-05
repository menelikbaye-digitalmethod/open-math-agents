import Mathlib

/-!
# Bound of the spinor element in Seiberg-Witten equation for a Kähler surface
Source: https://mathoverflow.net/questions/407298

Use the constant holomorphic section `(c,0)`, flat reference curvature, and the
Kähler contraction identity as in the question. In the ω direction the new
curvature has coefficient `-i Δu/4`; the (0,2) curvature vanishes for a Chern
connection. The norm in the new metric is `sqrt (exp (u x) * c^2)`, not `c`.
We model the nonnegative-sign Laplacian by the three properties of it needed
here (on constants, at maxima, and at minima).
-/
namespace OMA.S_mo_407298

noncomputable def CurvatureEq {X : Type} (lap : (X → ℝ) → X → ℝ) (t c : ℝ) (u : X → ℝ) : Prop :=
  ∀ x, -Complex.I * (lap u x : ℂ) / 4 + Complex.I * t =
    Complex.I / 4 * (Real.exp (u x) * c ^ 2 : ℝ)

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [Nonempty X]
      (Smooth : (X → ℝ) → Prop) (lap : (X → ℝ) → X → ℝ),
      (∀ a : ℝ, Smooth (fun _ => a)) →
      (∀ u, Smooth u → Continuous u) →
      (∀ (a : ℝ) (x : X), lap (fun _ => a) x = 0) →
      (∀ u, Smooth u → ∀ x, (∀ y, u y ≤ u x) → 0 ≤ lap u x) →
      (∀ u, Smooth u → ∀ x, (∀ y, u x ≤ u y) → lap u x ≤ 0) →
      ∀ (t c : ℝ), 0 < t → 0 < c →
      (∃ u, Smooth u ∧ CurvatureEq lap t c u) ∧
      (∀ u, Smooth u → CurvatureEq lap t c u →
        ∀ x, Real.sqrt (Real.exp (u x) * c ^ 2) = 2 * Real.sqrt t ∧
          u x = Real.log (4 * t / c ^ 2)) := by
  sorry

end OMA.S_mo_407298
