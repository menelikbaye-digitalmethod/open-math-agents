import Mathlib

/-! # Stein extension Theorem in Sobolev spaces involving time
Source: https://mathoverflow.net/questions/293687 -/

namespace OMA.S_mo_293687
open MeasureTheory Set
open scoped ENNReal NNReal

/-- A representative of a Bochner Sobolev function together with its weak derivatives,
starting at order zero. The norm used below is the sum of the derivative norms. -/
def TimeJet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : ℝ) (r s : ℕ) (u : Fin (r + 1) → ℝ → X) : Prop :=
  let μ := volume.restrict (Ioo 0 T)
  (∀ j, MemLp (u j) (s : ℝ≥0∞) μ) ∧
  ∀ (j : Fin r) (φ : ℝ → ℝ), ContDiff ℝ ⊤ φ →
    HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
    Integrable (fun t => deriv φ t • u j.castSucc t) μ ∧
    Integrable (fun t => φ t • u j.succ t) μ ∧
    (∫ t, deriv φ t • u j.castSucc t ∂μ) = -(∫ t, φ t • u j.succ t ∂μ)

/-- Bochner Sobolev extension from a bounded spatial extension and its restriction.
In the Stein application, `X = W^{m,p}(Ω)`, `Y = W^{m,p}(ℝⁿ)`, `R` is spatial
restriction, and `A` is supplied by the spatial Stein theorem. Equality under `R`
is equality of spatial a.e. classes. The theorem works for any such spatial pair,
so the same spatial operator works for every time interval, order and exponent. -/
theorem main :
    ∀ {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (R : Y →L[ℝ] X) (A : X →L[ℝ] Y), (∀ x, R (A x) = x) →
      ∃ C : ℝ≥0, 0 < C ∧ ∀ (T : ℝ) (r s : ℕ), 0 < T → 0 < r → 0 < s →
        ∃ E : (Fin (r + 1) → ℝ → X) →ₗ[ℝ] (Fin (r + 1) → ℝ → Y),
          (∀ u j t, E u j t = A (u j t)) ∧
          ∀ u, TimeJet T r s u →
            TimeJet T r s (E u) ∧
            (∀ᵐ t ∂(volume.restrict (Ioo 0 T)), ∀ j, R (E u j t) = u j t) ∧
            (∑ j, eLpNorm (E u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T))) ≤
              (C : ℝ≥0∞) * ∑ j, eLpNorm (u j) (s : ℝ≥0∞) (volume.restrict (Ioo 0 T)) := by
  sorry

end OMA.S_mo_293687
