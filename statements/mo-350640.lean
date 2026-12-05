import Mathlib

/-!
# Less regular version of the Gaussian free field
[Source](https://mathoverflow.net/questions/350640)

Replacing the Sobolev space `H¹(Ω)` by `L²(Ω)` (or any separable real Hilbert space `H`
with an orthonormal basis `(ψ_k)_{k ∈ ℕ}`) in the Karhunen–Loève / Gaussian free field
expansion `∑ k, ξ_k ψ_k` with i.i.d. standard normal `ξ_k ~ N(0, 1)` yields Gaussian white
noise:
1. Unlike the 1D Gaussian free field, the partial sums `∑_{k < N} ξ_k ψ_k` never converge
   in `H`: their expected squared norm is `N`, and they diverge in `H` almost surely.
2. Nevertheless, the object is well defined as a generalized random field (isonormal
   Gaussian process / white noise): there is a linear isometry `W : H →ₗᵢ[ℝ] Lp ℝ 2 P`
   such that for every test element `f ∈ H`, the paired partial sums
   `∑_{k < N} ⟪ψ_k, f⟫ ξ_k` converge in `L²(P)` to `W f`, each `W f` has centered
   Gaussian law `N(0, ‖f‖²)` (independent of the choice of orthonormal basis), and
   `W` has mean zero and covariance `E[W f · W g] = ⟪f, g⟫`.
-/

namespace OMA.S_mo_350640

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace

theorem main :
    ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (ψ : HilbertBasis ℕ ℝ H)
      {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (ξ : ℕ → Ω → ℝ),
      iIndepFun ξ P →
      (∀ k, Measurable (ξ k)) →
      (∀ k, P.map (ξ k) = gaussianReal 0 1) →
      (∀ N : ℕ, ∫ ω, ‖∑ k ∈ Finset.range N, ξ k ω • ψ k‖ ^ 2 ∂P = (N : ℝ)) ∧
      P {ω | ∃ x : H, Tendsto (fun N => ∑ k ∈ Finset.range N, ξ k ω • ψ k) atTop (nhds x)} = 0 ∧
      ∃ W : H →ₗᵢ[ℝ] Lp ℝ 2 P,
        (∀ f : H, Tendsto
          (fun N => ∫ ω, (∑ k ∈ Finset.range N, ⟪ψ k, f⟫ * ξ k ω - W f ω) ^ 2 ∂P)
          atTop (nhds 0)) ∧
        (∀ f : H, P.map (W f) = gaussianReal 0 ⟨‖f‖ ^ 2, sq_nonneg _⟩) ∧
        (∀ f : H, ∫ ω, W f ω ∂P = 0) ∧
        (∀ f g : H, ∫ ω, W f ω * W g ω ∂P = ⟪f, g⟫) := by
  sorry

end OMA.S_mo_350640
