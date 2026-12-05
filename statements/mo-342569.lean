import Mathlib

/-!
# Discrete maximum principle for implicit parabolic steps

Source: https://mathoverflow.net/questions/342569

At one time step, write the residual of the stencil as A q - B p - C g,
where q is the new interior vector, p is the preceding interior vector, and g
contains the prescribed boundary values used by the stencil. The entries of B
in the displayed scheme are the old-time stencil weights divided by the time
step. The matrix C collects boundary terms moved to the right-hand side.
A prescribed forcing cancels when comparing two residuals.

The comparison for arbitrary data is equivalent to entrywise nonnegativity
of the inverse and of its products with the two data matrices. These signs
give the maximum principle at every time level. Invertibility alone does
not imply it, even for one scalar interior equation.
-/

namespace OMA.S_mo_342569

open scoped Matrix

def Nonnegative {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∀ i j, 0 ≤ M i j

def stepResidual {m b : ℕ} (A B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin b) ℝ)
    (p q : Fin m → ℝ) (g : Fin b → ℝ) : Fin m → ℝ :=
  A *ᵥ q - B *ᵥ p - C *ᵥ g

def StepCompares {m b : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin b) ℝ) : Prop :=
  ∀ (p p' q q' : Fin m → ℝ) (g g' : Fin b → ℝ),
    p ≤ p' → g ≤ g' → stepResidual A B C p q g ≤ stepResidual A B C p' q' g' → q ≤ q'

theorem main :
    (∀ (m b : ℕ) (A W B : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin m) (Fin b) ℝ),
      W * A = 1 → A * W = 1 →
      (StepCompares A B C ↔ Nonnegative W ∧ Nonnegative (W * B) ∧ Nonnegative (W * C))) ∧
    (∀ (m b : ℕ) (A W B : ℕ → Matrix (Fin m) (Fin m) ℝ)
        (C : ℕ → Matrix (Fin m) (Fin b) ℝ)
        (u v : ℕ → Fin m → ℝ) (g h : ℕ → Fin b → ℝ),
      (∀ t, W t * A t = 1) → (∀ t, A t * W t = 1) →
      (∀ t, Nonnegative (W t) ∧ Nonnegative (W t * B t) ∧ Nonnegative (W t * C t)) →
      u 0 ≤ v 0 → (∀ t, g t ≤ h t) →
      (∀ t, stepResidual (A t) (B t) (C t) (u t) (u (t + 1)) (g t) ≤
        stepResidual (A t) (B t) (C t) (v t) (v (t + 1)) (h t)) →
      ∀ t, u t ≤ v t) ∧
    (∃ (A W B C : Matrix (Fin 1) (Fin 1) ℝ), W * A = 1 ∧ A * W = 1 ∧ ¬ StepCompares A B C) := by
  sorry

end OMA.S_mo_342569
