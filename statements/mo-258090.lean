import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Failure of interior elliptic regularity in `W^{1,1}`

Source: https://mathoverflow.net/questions/258090 (Marc Nardmann, 27 Dec 2016).

For `1 < p < ∞`, if `u ∈ L¹_loc(Ω)` and `f₁, ..., f_n ∈ L^p_loc(Ω)` satisfy
`∫_Ω u Δφ = - ∑ i, ∫_Ω f_i ∂_i φ` for all `φ ∈ C_c^∞(Ω, ℝ)` on an open set `Ω ⊆ ℝⁿ`, then
`u ∈ W^{1,p}_loc(Ω)`. The question asks whether this remains true for `p = 1`.

We formalize the `p = 1` statement (the statement is false, and will be refuted in the proof
via `u = ∂₁(-log(-log ‖x‖))` on the disk in `ℝ²`).
-/

namespace OMA.S_mo_258090

open MeasureTheory

/-- Partial derivative of `φ : (Fin n → ℝ) → ℝ` in coordinate direction `i`. -/
noncomputable def partialDeriv (n : ℕ) (i : Fin n) (φ : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => φ (Function.update x i t)) (x i)

/-- Standard Laplacian `∑ i, ∂_i^2 φ` on `Fin n → ℝ`. -/
noncomputable def laplacian (n : ℕ) (φ : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, partialDeriv n i (partialDeriv n i φ) x

/-- Candidate `p = 1` interior elliptic regularity statement (false for `p = 1`): if
`u ∈ L¹_loc(Ω)` and `f : Fin n → L¹_loc(Ω)` satisfy `Δ u = div f` weakly in `Ω ⊆ ℝⁿ` (`n ≥ 2`),
then `u` admits weak first partial derivatives in `L¹_loc(Ω)`. -/
theorem main :
    ∀ (n : ℕ) (_hn : 2 ≤ n) (Ω : Set (Fin n → ℝ)), IsOpen Ω →
      ∀ (u : (Fin n → ℝ) → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ),
        LocallyIntegrableOn u Ω →
        (∀ i : Fin n, LocallyIntegrableOn (f i) Ω) →
        (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ x in Ω, u x * laplacian n φ x) =
            - ∑ i : Fin n, ∫ x in Ω, f i x * partialDeriv n i φ x) →
        ∃ g : Fin n → (Fin n → ℝ) → ℝ,
          (∀ i : Fin n, LocallyIntegrableOn (g i) Ω) ∧
          ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
            (∫ x in Ω, u x * partialDeriv n i φ x) = - ∫ x in Ω, g i x * φ x := by
  sorry

end OMA.S_mo_258090
