import Mathlib

/-!
# Vanishing gradients in Rockafellar's multiplier method

Source: https://mathoverflow.net/questions/313455
Credit: @harryxo

The question asks how equations (33) and (36) in the cited paper imply
that the norms of the gradients at the iterates tend to zero.

Formalization notes
* The multiplier space is Euclidean space of arbitrary finite dimension.
  The map M is the gradient step with coefficient 2r in equation (25).
* The question refers to the proof on page 561. Its setting provides
  positive r, a continuously differentiable concave objective, bounded
  iterates from estimate (32), and a global maximizer of the objective
  from the Kuhn–Tucker hypothesis. The statement makes these facts explicit.
* The strict ascent inequality is as in the question. The error in (33)
  and the gradient norms use the usual limits of real sequences.
* A disproof would give inputs in this setting that satisfy both estimates
  but whose gradient norms fail to tend to zero.
-/

open Filter
open scoped Topology

namespace OMA.S_mo_313455

noncomputable def step {m : ℕ} (r : ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x + (2 * r) • gradient g x

theorem main :
    ∀ (m : ℕ) (r : ℝ) (g : EuclideanSpace ℝ (Fin m) → ℝ)
      (y : ℕ → EuclideanSpace ℝ (Fin m)),
      0 < r →
      ContDiff ℝ 1 g →
      ConcaveOn ℝ Set.univ g →
      (∃ z, ∀ x, g x ≤ g z) →
      Bornology.IsBounded (Set.range y) →
      (∀ k, g (y k) + r * ‖gradient g (y k)‖ ^ 2 < g (step r g (y k))) →
      Tendsto (fun k => g (y (k + 1)) - g (step r g (y k))) atTop (𝓝 0) →
      Tendsto (fun k => ‖gradient g (y k)‖) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_313455
