import Mathlib

/-! # A geometric property of certain Lie groups
https://mathoverflow.net/questions/338589 -/

namespace OMA.S_mo_338589

/-- Multiplication of translations and positive homotheties, in log-scale coordinates. -/
noncomputable def halfMul (n : ℕ) (a b : (Fin (n-1) → ℝ) × ℝ) : (Fin (n-1) → ℝ) × ℝ :=
  (fun i => a.1 i + Real.exp a.2 * b.1 i, a.2 + b.2)

/-- The example is the additive Lie group of the real plane. A translation-invariant
Riemannian metric is specified by its positive definite symmetric bilinear form `B`
at the identity. Its unit speed geodesic rays are `t ↦ x + t • v` with `B v v = 1`.
The conformal metric is `f² B`, so the length density on these rays is `f`. -/
theorem main :
    (∀ n : ℕ, 0 < n → ¬ ∃ e : (ℝ × ℝ) → (Fin (n-1) → ℝ) × ℝ,
      Continuous e ∧ Function.Bijective e ∧ ∀ a b, e (a + b) = halfMul n (e a) (e b)) ∧
    (∀ B : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) →ₗ[ℝ] ℝ,
      (∀ u v, B u v = B v u) → (∀ v ≠ 0, 0 < B v v) →
      ∃ f : (ℝ × ℝ) → ℝ, ContDiff ℝ ⊤ f ∧ (∀ p, 0 < f p) ∧
        ∀ x : ℝ × ℝ, ∃! v : ℝ × ℝ, B v v = 1 ∧
          ¬ MeasureTheory.IntegrableOn (fun t : ℝ => f (x + t • v)) (Set.Ici 0)) := by
  sorry

end OMA.S_mo_338589
