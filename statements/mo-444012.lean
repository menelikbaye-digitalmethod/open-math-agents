import Mathlib

/-!
# Failure of Calderón–Zygmund inequality at the endpoints

Source: https://mathoverflow.net/questions/444012
Credit: @lucataco

The asker wants to prove that the Calderón–Zygmund elliptic estimate
`‖∂ᵢ∂ⱼ u‖_{L^p} ≤ C ‖Δ u‖_{L^p}`, valid for `1 < p < ∞` and `u ∈ C_c^∞(ℝⁿ)`, fails at the
endpoints `p = 1` and `p = ∞`. For `p = 1` the asker writes out a proof and asks for it to be
checked; for `p = ∞` the asker writes that they are struggling to prove it and asks for input.

Status on the page: no answer. In the comments Giorgio Metafune suggests, for `p = ∞`, the
function `xy log(x² + y²)` multiplied by a cut-off, and points to a theorem of Ornstein.

What `main` states: the `p = ∞` endpoint, the part the asker says they cannot prove. For every
dimension `n ≥ 2` there is no real constant `C` such that for every smooth compactly supported
`u : ℝⁿ → ℝ` and all indices `i, j` the essential supremum of `∂ᵢ∂ⱼ u` is at most `C` times
the essential supremum of `Δ u`.

Conventions: `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with Lebesgue measure `volume`; `C_c^∞` means
`ContDiff ℝ ∞ u` together with `HasCompactSupport u`; the second partial derivative `∂ᵢ∂ⱼ u` at
`x` is the second Fréchet derivative evaluated on the standard basis vectors `eᵢ, eⱼ`; `Δ` is
Mathlib's Laplacian `InnerProductSpace.laplacian` (the trace of the second derivative); the
`L^∞` norm is `eLpNorm · ⊤ volume`. The hypothesis `n ≥ 2` is needed for a non-degenerate
statement: in dimension one `∂₁∂₁ u = Δ u` and the estimate holds trivially with `C = 1`.

Not stated here: the `p = 1` endpoint (for which the asker already has a proof and asks only for
a check). The proof file proves `main` with a family `x₀ x₁ ψ(|x|²) log(|x|² + ε²)` built on
Metafune's hint.
-/

namespace OMA.S_mo_444012

open MeasureTheory InnerProductSpace Laplacian
open scoped ContDiff

theorem main : ∀ n : ℕ, 2 ≤ n →
    ¬ ∃ C : ℝ, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ u → HasCompactSupport u →
      ∀ i j : Fin n,
        eLpNorm (fun x => iteratedFDeriv ℝ 2 u x
            ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]) ⊤ volume ≤
          ENNReal.ofReal C * eLpNorm (Δ u) ⊤ volume := by
  sorry

end OMA.S_mo_444012
