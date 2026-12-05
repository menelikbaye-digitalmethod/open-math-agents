import Mathlib

/-!
# Prescribed curvature on the trivial circle bundle over the two-torus

MathOverflow question 251943 asks whether every closed two-form pulled back to
a principal circle bundle is the curvature of a connection.
https://mathoverflow.net/questions/251943

Use the concrete bundle (ℝ/ℤ)² × (ℝ/ℤ) → (ℝ/ℤ)². In covering coordinates
(x, y, z), every smooth connection is dz + a dx + b dy, where a and b are
smooth periodic functions of (x, y). Translation invariance in z and the
unit coefficient of dz encode the principal circle action and normalization.
Every smooth base two-form f dx ∧ dy is closed, with f periodic in x and y.
The existence claim below specializes the question to this bundle.
-/

namespace OMA.S_mo_251943

def PeriodicInBoth (f : ℝ × ℝ → ℝ) : Prop :=
  (∀ x y : ℝ, f (x + 1, y) = f (x, y)) ∧
  (∀ x y : ℝ, f (x, y + 1) = f (x, y))

theorem main :
    ∀ f : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ f → PeriodicInBoth f →
      ∃ a b : ℝ × ℝ → ℝ, ContDiff ℝ ⊤ a ∧ ContDiff ℝ ⊤ b ∧
        PeriodicInBoth a ∧ PeriodicInBoth b ∧
          ∀ p, fderiv ℝ b p (1, 0) - fderiv ℝ a p (0, 1) = f p := by
  sorry

end OMA.S_mo_251943
