import Mathlib

/-!
# Limit of a multiple integral

Source: https://mathoverflow.net/questions/233462
Credit: @MattGaiser

Formalization notes: The four-dimensional box is written as a product of two squares, with
coordinates paired as (t₁,t₂) and (s₁,s₂). The measure is four-dimensional Lebesgue measure.
The real constants sigma and C are arbitrary because the question imposes no restrictions on
these prefactors. Integrability is asserted explicitly to rule out the default value of the
Bochner integral for a non-integrable function. The question asks for a finite limit, stated
as the existence of a real limit for all parameters in the specified ranges.
-/

open MeasureTheory Filter Set
open scoped Topology

namespace OMA.S_mo_233462

noncomputable def kernel (H K : ℝ) (p : ℝ × ℝ) : ℝ :=
  |(p.1*p.2) ^ (2*H-1) * (p.1^(2*H)+p.2^(2*H))^(K-2) +
    (2*H*K-1) * |p.1-p.2|^(2*H*K-2)|

def square (T : ℝ) : Set (ℝ × ℝ) := Icc (0:ℝ) T ×ˢ Icc (0:ℝ) T

noncomputable def integrand (H K θ : ℝ) (z : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  Real.exp (θ*(z.1.1-z.2.1)) * Real.exp (θ*(z.1.2-z.2.2)) *
    kernel H K z.1 * kernel H K z.2

noncomputable def integralValue (H K θ σ C T : ℝ) : ℝ :=
  (σ^4*C^2)/(4*T^(4*H*K)*Real.exp (2*θ*T)) *
    ∫ z in square T ×ˢ square T, integrand H K θ z ∂((volume.prod volume).prod (volume.prod volume))

theorem main :
    ∀ H K θ σ C : ℝ, 0 < H → H < 1 → 0 < K → K < 1 →
      1 < 2*H*K → 0 < θ →
      (∀ T : ℝ, 0 < T → IntegrableOn (integrand H K θ) (square T ×ˢ square T)
        ((volume.prod volume).prod (volume.prod volume))) ∧
      ∃ L : ℝ, Tendsto (integralValue H K θ σ C) atTop (𝓝 L) := by
  sorry

end OMA.S_mo_233462
