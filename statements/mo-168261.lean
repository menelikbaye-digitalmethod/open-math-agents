import Mathlib

/-!
# Continuity of weak solutions of a linear ODE with discontinuous coefficients

Source: https://mathoverflow.net/questions/168261 (Gateau au fromage).
Credit: @matteson

The source motivates continuity by the absence of a Dirac mass in A(t)X(t),
but does not specify the notion of solution or coefficient regularity. We
make that reading precise: X and A X are locally integrable on an open time
interval, and the ODE holds distributionally. The conclusion is existence
of a continuous representative, not continuity of every pointwise version
of an almost-everywhere defined function.

The product integrability assumption is explicit; it is the condition that
the right-hand side represents a regular distribution. It is satisfied,
for example, by locally bounded coefficients with jump discontinuities and
locally integrable X. No continuity or differentiability of A is imposed.
The integral identity in the conclusion also gives local absolute continuity.
-/

namespace OMA.S_mo_168261

open scoped ContDiff

def IsWeakSolutionOn {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ → Fin n → ℝ) (J : Set ℝ) : Prop :=
  MeasureTheory.LocallyIntegrableOn x J MeasureTheory.volume ∧
  MeasureTheory.LocallyIntegrableOn (fun t => (A t).mulVec (x t)) J
    MeasureTheory.volume ∧
  ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ J →
    ∀ i : Fin n,
      (∫ t : ℝ, deriv φ t * x t i) =
        -(∫ t : ℝ, φ t * ((A t).mulVec (x t)) i)

theorem main :
    ∀ n : ℕ, 0 < n →
    ∀ J : Set ℝ, IsOpen J → J.OrdConnected → J.Nonempty →
    ∀ (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (x : ℝ → Fin n → ℝ),
      IsWeakSolutionOn A x J →
      ∃ y : ℝ → Fin n → ℝ,
        ContinuousOn y J ∧
        (∀ᵐ t ∂(MeasureTheory.volume.restrict J), y t = x t) ∧
        (∀ s ∈ J, ∀ t ∈ J,
          y t = y s + ∫ r in s..t, (A r).mulVec (y r)) := by
  sorry

end OMA.S_mo_168261
