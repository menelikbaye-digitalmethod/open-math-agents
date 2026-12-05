import Mathlib

/-!
# The Poincaré Lemma for `W^{1,1}` vector fields on `ℝ^N`

Source: https://mathoverflow.net/questions/350074

Given an integrable function `f ∈ L¹(ℝ^N)` with `∫ f = 0`, the question asks
whether there exists a vector field `X ∈ W^{1,1}(ℝ^N)` such that `div X = f`.

Conventions taken here:
* `ℝ^N` is `Fin N → ℝ` equipped with Lebesgue `volume` measure (`N ≥ 1`).
* `X ∈ W^{1,1}(ℝ^N)` means each component `X · i` is in `L¹` and has weak partial
  derivatives `dX i j ∈ L¹` satisfying
  `∫ x, dX i j x * ψ x = -∫ x, X x i * fderiv ℝ ψ x (Pi.single j 1)` for all
  `ψ ∈ C_c^∞(ℝ^N)`, with `∑ i, dX i i = f` a.e.
-/

open MeasureTheory

namespace OMA.S_mo_350074

/-- Claim: for every `N ≥ 1` and every `f ∈ L¹(ℝ^N)` with `∫ f = 0`, there
exists `X ∈ W^{1,1}(ℝ^N)` with `div X = f`. -/
theorem main :
    ∀ (N : ℕ) [NeZero N] (f : (Fin N → ℝ) → ℝ),
      Integrable f volume →
      ∫ x, f x = 0 →
      ∃ (X : (Fin N → ℝ) → (Fin N → ℝ))
        (dX : Fin N → Fin N → (Fin N → ℝ) → ℝ),
        (∀ i, Integrable (fun x => X x i) volume) ∧
        (∀ i j, Integrable (dX i j) volume) ∧
        (∀ (i j : Fin N) (ψ : (Fin N → ℝ) → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          ∫ x, dX i j x * ψ x =
            -∫ x, X x i * fderiv ℝ ψ x (Pi.single j 1)) ∧
        (∀ᵐ x, ∑ i : Fin N, dX i i x = f x) := by
  sorry

end OMA.S_mo_350074
