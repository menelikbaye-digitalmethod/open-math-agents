import Mathlib

/-!
# Flows of ODEs with Zygmund coefficients need not be Zygmund

Source: https://mathoverflow.net/questions/320911
Credit: Sudharsan Rajendiran

A Zygmund function (class 𝒞¹ in the Zygmund scale) is a continuous f with
|f(x + h) + f(x - h) - 2 f(x)| ≤ C |h|. Such vector fields have unique integral curves, but
the class is not stable under composition. The asker writes that they believe the following is
true (and asks for an elementary example): there is a Zygmund function f(u, s) on ℝ² such that
the unique solution φ of ∂φ/∂t (t, s) = f(φ(t, s), s), φ(0, s) = s, is not Zygmund in any
neighbourhood of 0. We state this claim.

Formalization conventions:
* ℝ² is ℝ × ℝ (with its sup norm; all norms are equivalent, which only changes the constant C).
* f is Zygmund on ℝ²: continuous with a global constant C. φ is Zygmund on a set U if it is
  continuous on U and the second-difference bound holds whenever x - h, x, x + h ∈ U.
* The solution is only required on the ball of radius ε about (0, 0); for small ε such a
  solution exists (Peano) and is unique (the Osgood condition holds for Zygmund fields), so the
  statement says that for every ε > 0 every such local solution fails to be Zygmund on that ball.
-/

namespace OMA.S_mo_320911

/-- f : ℝ × ℝ → ℝ is Zygmund on the set U. -/
def ZygmundOn (f : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) : Prop :=
  ContinuousOn f U ∧ ∃ C : ℝ, ∀ x h : ℝ × ℝ, x ∈ U → x + h ∈ U → x - h ∈ U →
    |f (x + h) + f (x - h) - 2 * f x| ≤ C * ‖h‖

/-- φ solves ∂φ/∂t (t, s) = f(φ(t, s), s), φ(0, s) = s, on the ball of radius ε about 0. -/
def IsLocalFlow (f : ℝ × ℝ → ℝ) (ε : ℝ) (φ : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ Metric.ball (0 : ℝ × ℝ) ε,
      HasDerivAt (fun t : ℝ => φ (t, p.2)) (f (φ p, p.2)) p.1) ∧
    ∀ s : ℝ, ((0 : ℝ), s) ∈ Metric.ball (0 : ℝ × ℝ) ε → φ (0, s) = s

theorem main :
    ∃ f : ℝ × ℝ → ℝ, ZygmundOn f Set.univ ∧
      ∀ ε : ℝ, 0 < ε → ∀ φ : ℝ × ℝ → ℝ, IsLocalFlow f ε φ →
        ¬ ZygmundOn φ (Metric.ball (0 : ℝ × ℝ) ε) := by
  sorry

end OMA.S_mo_320911
