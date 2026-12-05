import Mathlib

/-!
# The Chernoff exponent at the neck of the condensed DNLS microcanonical surface

Source: https://arxiv.org/abs/2611.02025 (Claudio Arezzo, Antonello Scardicchio, *An entropic
barrier to equilibration in the discrete nonlinear Schrödinger equation: Rigorous bounds for the
microcanonical Brownian motion*, Section 4: equation (eq:minF) behind Proposition (the neck
valley), and the discussion of Φ₁ just before it)

> F(z₁,z₂) = z₁ + z₂ + (a² − z₁² − z₂²)₊ / max(z₂, a/2), z_i = q_i/√N, with (x)₊ = max(x,0) [...]
> The exponent of (eq:valley) follows from an elementary inequality: at z₁ = a/√2,
> min_{z₂ ≥ 0} F(a/√2, z₂) = √2 a, attained at z₂ = a/√2, i.e. at the neck.

> Φ₁(z) = z + √(a² − z²). Φ₁ is the ℓ¹ norm of the two spikes at fixed ℓ² norm a. It is maximal
> at z = a/√2 [...] There Φ₁ = √2 a.

What is stated: for every energy density ε > 2 and a = √(ε − 2) (the paper's notation),
(1) √2·a is the least value of z₂ ↦ F(a/√2, z₂) over z₂ ≥ 0, and it is attained at z₂ = a/√2;
(2) √2·a is the greatest value of Φ₁ on the range 0 ≤ z ≤ a where Φ₁ is defined, and it is
attained at z = a/√2. The probabilistic estimates (the tilted bound, Proposition (the neck valley))
are not formalized here.

Conventions: (x)₊ is `max x 0`; √ is `Real.sqrt`; `IsLeast S m` / `IsGreatest S m` say that m is
in S and is a lower / upper bound of S; the minimum over z₂ ≥ 0 is taken over `Set.Ici 0`.
-/

namespace OMA.S_arxiv_2611_02025

/-- The Chernoff exponent `F(z₁,z₂)` of equation (eq:Fchernoff), with parameter `a`. -/
noncomputable def F (a z₁ z₂ : ℝ) : ℝ :=
  z₁ + z₂ + max (a ^ 2 - z₁ ^ 2 - z₂ ^ 2) 0 / max z₂ (a / 2)

/-- The two-spike ℓ¹ norm `Φ₁(z) = z + √(a² − z²)`. -/
noncomputable def Φ₁ (a z : ℝ) : ℝ := z + Real.sqrt (a ^ 2 - z ^ 2)

theorem main :
    ∀ ε : ℝ, 2 < ε →
      let a := Real.sqrt (ε - 2)
      IsLeast ((fun z₂ => F a (a / Real.sqrt 2) z₂) '' Set.Ici 0) (Real.sqrt 2 * a) ∧
      F a (a / Real.sqrt 2) (a / Real.sqrt 2) = Real.sqrt 2 * a ∧
      IsGreatest (Φ₁ a '' Set.Icc 0 a) (Real.sqrt 2 * a) ∧
      Φ₁ a (a / Real.sqrt 2) = Real.sqrt 2 * a := by
  sorry

end OMA.S_arxiv_2611_02025
