import Mathlib

/-!
# Minkowski sums with convex curves without pointwise Fourier decay

Source: https://arxiv.org/abs/2608.28770
-- Credit: @max-otc

Claim (from the abstract): there is a strictly convex Lipschitz graph `Γ ⊂ ℝ²` over an interval
of positive length with `T(Γ) = 1`, where
`T(Γ) = inf { t : ∀ compact E ⊂ ℝ², dim_H E > t → |E + Γ| > 0 }`,
such that for every nontrivial subarc `Γ₀` of `Γ` and every `α > 0`,
`limsup_{|ξ| → ∞} |ξ|^α |FT(H^1|_{Γ₀})(ξ)| = ∞`.

Conventions: `ℝ²` is `EuclideanSpace ℝ (Fin 2)`, `|·|` is Lebesgue measure `volume`, `dim_H` is
`dimH`, `H^1` is `MeasureTheory.Measure.hausdorffMeasure 1`, and the Fourier transform is
`ν̂(ξ) = ∫ e^{-2πi x·ξ} dν(x)`. `T(Γ)` is taken in `ℝ≥0∞`. The statement `limsup = ∞` is
expressed as: for all `C` and `R` there is `ξ` with `|ξ| ≥ R` and `|ξ|^α |ν̂(ξ)| > C`.
A nontrivial subarc is the part of the graph over `[c, d]` with `a ≤ c < d ≤ b`.
-/

open scoped Pointwise ENNReal NNReal
open MeasureTheory Set

namespace OMA.S_arxiv_2608_28770

/-- The graph of `f` over the set `s`, as a subset of `ℝ²`. -/
def graphOver (f : ℝ → ℝ) (s : Set ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  (fun x : ℝ => !₂[x, f x]) '' s

/-- `T(Γ) = inf { t : ∀ compact E, dim_H E > t → |E + Γ| > 0 }`. -/
noncomputable def T (Γ : Set (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
  sInf {t : ℝ≥0∞ | ∀ E : Set (EuclideanSpace ℝ (Fin 2)), IsCompact E →
    t < dimH E → 0 < volume (E + Γ)}

/-- Fourier transform of `H^1` restricted to `Γ₀`, with `ν̂(ξ) = ∫ e^{-2πi x·ξ} dν(x)`. -/
noncomputable def arclengthFT (Γ₀ : Set (EuclideanSpace ℝ (Fin 2)))
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ x, Complex.exp (-(2 * Real.pi : ℂ) * Complex.I * ((inner ℝ x ξ : ℝ) : ℂ))
    ∂((Measure.hausdorffMeasure 1).restrict Γ₀)

theorem main :
    ∃ (a b : ℝ) (f : ℝ → ℝ), a < b ∧
      StrictConvexOn ℝ (Icc a b) f ∧
      (∃ K : ℝ≥0, LipschitzOnWith K f (Icc a b)) ∧
      T (graphOver f (Icc a b)) = 1 ∧
      ∀ c d : ℝ, a ≤ c → c < d → d ≤ b → ∀ α : ℝ, 0 < α →
        ∀ C R : ℝ, ∃ ξ : EuclideanSpace ℝ (Fin 2), R ≤ ‖ξ‖ ∧
          C < ‖ξ‖ ^ α * ‖arclengthFT (graphOver f (Icc c d)) ξ‖ := by
  sorry

end OMA.S_arxiv_2608_28770
