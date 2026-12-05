import Mathlib

/-!
# `L^p`-convergence of submartingale

Source: https://mathoverflow.net/questions/397788
Credit: @yhay81

The question starts: "Let `p ≥ 1`. Consider a `ℱ_k`-submartingale `(X_k)_k` in `L^p`. We can
prove easily that `(X_k)_k` converges in `L^p` if and only if `(|X_k|^p)_k` is uniformly
integrable." It then asks for other conditions equivalent to `L^p`-convergence of a
submartingale for `p > 1`.

Stated here: the quoted equivalence, for real-valued discrete-time submartingales on a
probability space and finite `p ≥ 1`. Uniform integrability of `(|X_k|^p)_k` is written with
Mathlib's `UniformIntegrable X p μ` (measurability, uniform absolute continuity of the `p`-th
powers, and a uniform bound on the `L^p` norms), which on a probability space is the usual
uniform integrability of the family `|X_k|^p`. Convergence in `L^p` means that there is `Y`
in `L^p` with `‖X_k - Y‖_p → 0`.

Not stated here: the request for further equivalent conditions when `p > 1`.
-/

namespace OMA.S_mo_397788

open MeasureTheory Filter Topology

/-- A submartingale in `L^p` (`1 ≤ p < ∞`) converges in `L^p` if and only if it is uniformly
integrable in `L^p`. -/
theorem main :
    ∀ (Ω : Type) [m0 : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (p : ENNReal), 1 ≤ p → p ≠ ⊤ →
      Submartingale X ℱ μ → (∀ k, MemLp (X k) p μ) →
      ((∃ Y : Ω → ℝ, MemLp Y p μ ∧ Tendsto (fun k => eLpNorm (X k - Y) p μ) atTop (𝓝 0)) ↔
        UniformIntegrable X p μ) := by
  sorry

end OMA.S_mo_397788
