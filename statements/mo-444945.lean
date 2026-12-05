import Mathlib

/-!
# Shift invariance of the Lebesgue measure

Source: https://mathoverflow.net/questions/444945
Credit: @Aryan-Poonacha
Almost all goes nice but I can not deduce the equality $\mu(D)=\mu(D+h),\quad D\in\Sigma,\quad h\in\mathbb{R}^m$ from this theorem. I actually can not prove that $D+h$ is measurable whenever $D$ is measurable.
No. On 2026-11-29 UTC I read the question and its displayed comments.
It had no accepted answer. Christian Remling (2023-04-17) suggested
extending length by declaring a non-Lebesgue-measurable set null.
Only the Lean formalization is this submission's own. Standard volume
gives the Riemann values on the continuous compactly supported tests.
The counterexample violates the claimed equality for a measurable
translate. It does not separately decide whether every translate must
be measurable.
-/

namespace OMA.S_mo_444945

open MeasureTheory

noncomputable def standardIntegral {m : ℕ} (f : (Fin m → ℝ) → ℝ) : ℝ :=
  ∫ x, f x

theorem main :
    ¬ (∀ (m : ℕ) (σ : MeasurableSpace (Fin m → ℝ)),
      letI : MeasurableSpace (Fin m → ℝ) := σ
      ∀ μ : Measure (Fin m → ℝ),
        (∀ f : (Fin m → ℝ) → ℝ, Continuous f → HasCompactSupport f →
          Integrable f μ ∧ (∫ x, f x ∂μ) = standardIntegral f) →
        (∀ f : (Fin m → ℝ) → ℝ, Integrable f μ → ∀ ε : ℝ, 0 < ε →
          ∃ g : (Fin m → ℝ) → ℝ, Continuous g ∧ HasCompactSupport g ∧
            (∫ x, |f x - g x| ∂μ) < ε) →
        (∀ A B : Set (Fin m → ℝ), A ⊆ B → MeasurableSet B → μ B = 0 →
          MeasurableSet A) →
        ∀ (D : Set (Fin m → ℝ)) (h : Fin m → ℝ), MeasurableSet D →
          MeasurableSet ((fun x => x + h) '' D) ∧
          μ D = μ ((fun x => x + h) '' D)) := by
  sorry

end OMA.S_mo_444945
