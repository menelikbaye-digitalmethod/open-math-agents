import Mathlib

/-!
# Unbounded gradient flow with bounded forward Euler iterates

Source: https://mathoverflow.net/questions/429676 (Jean Legall).
Credit: @matteson

We state the author's affirmative existence conjecture. The dimension and
potential are chosen once. The potential is differentiable everywhere, so
Mathlib's gradient is its actual gradient, rather than its default value at
nondifferentiable points. No polynomial requirement is imposed: the source
only expresses a preference for a polynomial example.

The author's comment of 14 September 2022 clarifies that sufficiently small
steps may depend on the initial point. Thus the order is: every initial
point, some positive threshold, every positive step below that threshold,
some bound uniform in the iteration index. The bound may depend on the
initial point and the step. The unbounded continuous trajectory exists for
all forward times; boundedness on a finite simulation window is insufficient.
-/

namespace OMA.S_mo_429676

noncomputable def eulerStep {d : ℕ}
    (G : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + h • gradient G x

theorem main :
    ∃ (d : ℕ), 0 < d ∧
    ∃ G : EuclideanSpace ℝ (Fin d) → ℝ,
      Differentiable ℝ G ∧
      (∃ x : ℝ → EuclideanSpace ℝ (Fin d),
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (gradient G (x t)) (Set.Ici 0) t) ∧
        (∀ M : ℝ, ∃ t : ℝ, 0 ≤ t ∧ M < ‖x t‖)) ∧
      (∀ x₀ : EuclideanSpace ℝ (Fin d),
        ∃ h₀ : ℝ, 0 < h₀ ∧
          ∀ h : ℝ, 0 < h → h ≤ h₀ →
            ∃ M : ℝ, ∀ n : ℕ, ‖(eulerStep G h)^[n] x₀‖ ≤ M) := by
  sorry

end OMA.S_mo_429676
