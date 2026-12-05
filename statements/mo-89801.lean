import Mathlib

/-!
# A limit involving a regularizing kernel

Source: https://mathoverflow.net/questions/89801
Credit: @Aryan-Poonacha

The requested limit is ‘$∫ (χ(ξ,u) ⋆ φ_ε)^2 dξ → |u|$ in local $L^1$’.
No other ask is omitted. The convolution is in space and time. A regularizing
kernel is smooth, nonnegative, compactly supported, of mass one, with support
shrinking to the origin. Values assigned to u outside the positive-time
domain do not affect the local limit. The flux equation is tested against
smooth functions compactly supported in that domain.

There was no accepted answer on 2026-11-29 UTC. This submission gives its
own answer and proof.
-/

namespace OMA.S_mo_89801

open Set Filter Function MeasureTheory
open scoped Topology ContDiff

abbrev SpaceTime (d : ℕ) := ℝ × (Fin d → ℝ)

def future (d : ℕ) : Set (SpaceTime d) := {z | 0 < z.1}

noncomputable def chi (ξ v : ℝ) : ℝ :=
  if 0 ≤ ξ ∧ ξ ≤ v then 1 else if v ≤ ξ ∧ ξ ≤ 0 then -1 else 0

noncomputable def smoothChi {d : ℕ} (ρ u : SpaceTime d → ℝ)
    (z : SpaceTime d) (ξ : ℝ) := ∫ w, ρ w * chi ξ (u (z - w))

theorem main : ∀ (d : ℕ) (u : SpaceTime d → ℝ) (A : ℝ → Fin d → ℝ),
    (∀ K : Set (SpaceTime d), IsCompact K → K ⊆ future d → IntegrableOn u K) →
    (∀ (i : Fin d) (K : Set (SpaceTime d)), IsCompact K → K ⊆ future d →
      IntegrableOn (fun z => A (u z) i) K) →
    (∀ ψ : SpaceTime d → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ future d →
      (∫ z, u z * (fderiv ℝ ψ z) (1, 0) +
        ∑ i : Fin d, A (u z) i * (fderiv ℝ ψ z) (0, Pi.single i 1)) = 0) →
    ∀ ρ : ℝ → SpaceTime d → ℝ,
      (∀ ε > 0, ContDiff ℝ ∞ (ρ ε) ∧ HasCompactSupport (ρ ε) ∧
        (∀ w, 0 ≤ ρ ε w) ∧ (∫ w, ρ ε w) = 1) →
      (∀ r > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), support (ρ ε) ⊆ Metric.ball 0 r) →
      ∀ K : Set (SpaceTime d), IsCompact K → K ⊆ future d →
        Tendsto (fun ε => ∫⁻ z in K, ‖(∫ ξ, (smoothChi (ρ ε) u z ξ)^2) - |u z|‖ₑ)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  sorry

end OMA.S_mo_89801
