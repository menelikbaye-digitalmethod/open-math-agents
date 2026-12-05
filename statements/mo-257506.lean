import Mathlib

/-! # Polynomial interpolants in quadrature points and L2 convergence spectral rate
Source: https://mathoverflow.net/questions/257506

For a measure carried by Ω, at the distinct roots of its degree-N orthogonal polynomial,
the L² interpolation error is controlled by every degree-<N uniform approximation error
on Ω. Thus any available uniform approximation rate transfers with an N-independent factor.
-/
namespace OMA.S_mo_257506
open MeasureTheory Polynomial

theorem main : ∀ (Ω : Set ℝ) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hΩ : ∀ᵐ t ∂μ, t ∈ Ω) (hm : ∀ r : ℝ[X], Integrable (fun t => r.eval t) μ)
    (N : ℕ) (hN : 0 < N) (g : ℝ[X]) (hg : g.Monic) (hd : g.natDegree = N)
    (orth : ∀ r : ℝ[X], r.natDegree < N → ∫ t, g.eval t * r.eval t ∂μ = 0)
    (x : Fin N → ℝ) (hx : Function.Injective x) (hxΩ : ∀ i, x i ∈ Ω)
    (roots : ∀ i, g.eval (x i) = 0) (f : ℝ → ℝ) (hf : MemLp f 2 μ)
    (q : ℝ[X]) (hq : q.natDegree < N) (E : ℝ) (hE : 0 ≤ E)
    (approx : ∀ t ∈ Ω, |f t - q.eval t| ≤ E),
    Real.sqrt (∫ t, (f t - (Lagrange.interpolate Finset.univ x (fun i => f (x i))).eval t)^2 ∂μ) ≤
      2 * Real.sqrt (μ.real Set.univ) * E := by sorry

end OMA.S_mo_257506
