import Mathlib

/-!
# Cancellation in the material derivative on a moving domain

Source: https://mathoverflow.net/questions/141868
Credit: @marcusbuffett

The material derivative is the sum of the Eulerian time derivative
and the derivative in the velocity direction. Wherever the pointwise
chain rule applies, the sum is the derivative of the prescribed
pullback and is continuous if that derivative is continuous. Its
two terms can each be discontinuous. Translating the spatial coordinate
by any differentiable path with discontinuous derivative realizes
that cancellation.
-/

namespace OMA.S_mo_141868

universe v

theorem main :
    (∀ (H : Type) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (K : ℝ → Type) (push : ∀ t, H ≃ K t) (v dv : ℝ → H),
      (∀ t, HasDerivAt v (dv t) t) → Continuous dv →
      let u (t : ℝ) := push t (v t)
      let pullback (t : ℝ) := (push t).symm (u t)
      (∀ t, HasDerivAt pullback (dv t) t) ∧ Continuous (deriv pullback)) ∧
    (∀ (X : Type v) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (D : ℝ → X → E) (V : ℝ → X → E) (u : ℝ × E → ℝ) (v : ℝ → X → ℝ)
      (du : ℝ → X → (ℝ × E →L[ℝ] ℝ)) (dv : ℝ → X → ℝ),
      (∀ t x, u (t, D t x) = v t x) →
      (∀ t x, HasDerivAt (fun s => D s x) (V t x) t) →
      (∀ t x, HasFDerivAt u (du t x) (t, D t x)) →
      (∀ t x, HasDerivAt (fun s => v s x) (dv t x) t) →
      (∀ x, Continuous (fun t => dv t x)) →
      (∀ t x, du t x (1, 0) + du t x (0, V t x) = dv t x) ∧
      (∀ x, Continuous (fun t => du t x (1, 0) + du t x (0, V t x)))) ∧
    (∀ (d w : ℝ → ℝ), d 0 = 0 → (∀ t, HasDerivAt d (w t) t) → ¬ Continuous w →
      let D (t x : ℝ) := x + d t
      let u (t x : ℝ) := x - d t
      (∀ x, D 0 x = x) ∧ (∀ t x, u t (D t x) = x) ∧
      (∀ t x, HasDerivAt (fun s => D s x) (w t) t) ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-w t) t) ∧
      (∀ t x, HasDerivAt (u t) 1 x) ∧
      ¬ Continuous (fun t => -w t) ∧ Continuous (fun t => -w t + w t)) := by
  sorry

end OMA.S_mo_141868
