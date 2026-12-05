import Mathlib

/-!
# Uniqueness and a minimum formula for a one-sided constrained ODE

Source: https://mathoverflow.net/questions/441965
Credit: @t1c1

Given bounded measurable h on [0, oo) and a >= 0, the asker seeks a Lipschitz u with u >= 0,
u' >= h, u (u' - h) = 0 and u(0) = a, and conjectures that the solution is unique and that
u(T) = min { p(T) : p >= 0, p' >= h }. `main` states both claims; the competitors p are Lipschitz
on [0, oo) with p(0) = a (the asker confirms u(0) = a in a comment). Derivatives are `deriv`, and
the conditions on derivatives are required almost everywhere on (0, oo).
-/

namespace OMA.S_mo_441965

open MeasureTheory Set

/-- `u` solves the problem with data `h` and `a`: `u` is Lipschitz on `[0, oo)`, `u >= 0` there,
`h <= u'` and `u * (u' - h) = 0` almost everywhere on `(0, oo)`, and `u 0 = a`. -/
def IsSol (h : ℝ → ℝ) (a : ℝ) (u : ℝ → ℝ) : Prop :=
  (∃ K, LipschitzOnWith K u (Ici 0)) ∧ (∀ t, 0 ≤ t → 0 ≤ u t) ∧
    (∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), h t ≤ deriv u t) ∧
    (∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), u t * (deriv u t - h t) = 0) ∧ u 0 = a

/-- `p` is a competitor: Lipschitz on `[0, oo)`, `p >= 0` there, `h <= p'` almost everywhere on
`(0, oo)`, and `p 0 = a`. -/
def IsAdm (h : ℝ → ℝ) (a : ℝ) (p : ℝ → ℝ) : Prop :=
  (∃ K, LipschitzOnWith K p (Ici 0)) ∧ (∀ t, 0 ≤ t → 0 ≤ p t) ∧
    (∀ᵐ t ∂(volume.restrict (Ioi (0:ℝ))), h t ≤ deriv p t) ∧ p 0 = a

theorem main : ∀ (h : ℝ → ℝ), Measurable h → (∃ M, ∀ t, 0 ≤ t → |h t| ≤ M) →
    ∀ (a : ℝ), 0 ≤ a →
      (∀ u v, IsSol h a u → IsSol h a v → ∀ t, 0 ≤ t → u t = v t) ∧
      (∀ u, IsSol h a u → ∀ T, 0 ≤ T → IsLeast {y | ∃ p, IsAdm h a p ∧ y = p T} (u T)) := by
  sorry

end OMA.S_mo_441965
