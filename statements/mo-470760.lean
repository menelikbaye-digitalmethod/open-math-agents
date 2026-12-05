import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Probability.Distributions.Gaussian.Real

/-! The proposed estimate ranges over all β < α < 0 and p ∈ [1,∞].
A counterexample on ℝ with p=∞, α=−2, β=−6 refutes it. For negative index −2k,
the inhomogeneous heat norm on bounded smooth functions is the supremum of
t^k |exp(tΔ)u(x)| over 0<t≤1 and x∈ℝ. The Gaussian has variance 2t.
This is the heat characterization of the inhomogeneous Besov norm; replacing it
by an equivalent Littlewood–Paley norm does not affect a rate estimate.
Ordinary rescaled convolution is written after the substitution y=δz.
Source: https://mathoverflow.net/questions/470760 (Marco, CC BY-SA).
-/

namespace OMA.S_mo_470760
open MeasureTheory ProbabilityTheory Set
open scoped ContDiff

def IsMollifier (ρ : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∀ z, 0 ≤ ρ z) ∧
  (∀ z, ρ (-z) = ρ z) ∧ Function.support ρ ⊆ Set.Icc (-1) 1 ∧ (∫ z, ρ z) = 1

noncomputable def mollify (ρ u : ℝ → ℝ) (δ x : ℝ) : ℝ :=
  ∫ z, ρ z * u (x - δ*z)

noncomputable def heat (u : ℝ → ℝ) (t x : ℝ) : ℝ :=
  ∫ y, u (x+y) ∂gaussianReal 0 (2 * t.toNNReal)

noncomputable def heatValues (k : ℕ) (u : ℝ → ℝ) : Set ℝ :=
  {a | ∃ t x : ℝ, 0 < t ∧ t ≤ 1 ∧ a = t^k * |heat u t x|}

noncomputable def heatNorm (k : ℕ) (u : ℝ → ℝ) : ℝ := sSup (heatValues k u)

/-- A bounded smooth counterexample for arbitrarily small mollification scales.
Both norms are finite, and no constant gives the proposed fourth-order rate. -/
theorem main : ∃ ρ u : ℝ → ℝ, IsMollifier ρ ∧ ContDiff ℝ ∞ u ∧
    (∀ x, |u x| ≤ 1) ∧ BddAbove (heatValues 1 u) ∧
    (∀ δ > 0, BddAbove (heatValues 3 (fun x => u x - mollify ρ u δ x))) ∧
    ∀ C η : ℝ, 0 < C → 0 < η → ∃ δ : ℝ, 0 < δ ∧ δ < η ∧
      C*δ^4*heatNorm 1 u < heatNorm 3 (fun x => u x - mollify ρ u δ x) := by
  sorry

end OMA.S_mo_470760
