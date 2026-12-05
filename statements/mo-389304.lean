import Mathlib

/-!
# Explicit computation of a norm in context of operator-semigroups and differential equations

Source: https://mathoverflow.net/questions/389304
Credit: @marcusbuffett
-/

namespace OMA.S_mo_389304

open scoped BigOperators

open scoped NNReal

/-- The supremum of the original norm along the forward orbit. -/
noncomputable def orbitNorm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ≥0 → X →L[ℝ] X) (x : X) : ℝ :=
  ⨆ t : ℝ≥0, ‖T t x‖

/-- For a bounded strongly continuous semigroup, the orbit norm is
equivalent to the original norm and makes every operator contractive.
It is the pointwise least norm with those domination and contraction
properties. -/
theorem main :
    ∀ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      (T : ℝ≥0 → X →L[ℝ] X) (M : ℝ),
    T 0 = ContinuousLinearMap.id ℝ X →
    (∀ s t, T (s + t) = (T s).comp (T t)) →
    (∀ x, Continuous fun t => T t x) →
    (∀ t, ‖T t‖ ≤ M) →
    (∀ x, ‖x‖ ≤ orbitNorm T x ∧ orbitNorm T x ≤ M * ‖x‖) ∧
    (∀ x y, orbitNorm T (x + y) ≤ orbitNorm T x + orbitNorm T y) ∧
    (∀ (a : ℝ) x, orbitNorm T (a • x) = ‖a‖ * orbitNorm T x) ∧
    (∀ t x, orbitNorm T (T t x) ≤ orbitNorm T x) ∧
    (∀ p : X → ℝ, (∀ x, ‖x‖ ≤ p x) →
      (∀ t x, p (T t x) ≤ p x) → ∀ x, orbitNorm T x ≤ p x) := by sorry

end OMA.S_mo_389304
