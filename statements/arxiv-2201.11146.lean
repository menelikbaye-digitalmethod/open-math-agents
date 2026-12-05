import Mathlib

/-!
# Second-moment growth under nonlocal diffusion

Xiao Xu, Marta D'Elia, Christian Glusa, and John T. Foster,
*Machine-learning of nonlocal kernels for anomalous subsurface transport from breakthrough curves*,
Section 3.3, equation (14).
https://arxiv.org/abs/2201.11146

For the whole-line diffusion equation (9), the non-advective constraint (12)
makes the rate of mean square displacement equal to the second moment of the
interaction kernel. The statement makes explicit the integrability for Fubini
and the differentiation under the spatial integral used in the paper.
-/

namespace OMA.S_arxiv_2201_11146

open MeasureTheory Set

def interaction (c ω : ℝ → ℝ) (x ξ : ℝ) : ℝ :=
  (c (x + ξ) - c x) * ω ξ

noncomputable def msd (c : ℝ → ℝ → ℝ) (mass x₀ t : ℝ) : ℝ :=
  (∫ x, c t x * (x - x₀) ^ 2) / mass

theorem main :
    ∀ (c : ℝ → ℝ → ℝ) (ω : ℝ → ℝ) (t δ mass x₀ : ℝ),
    let ν := volume.restrict (Ioc (-δ) δ)
    let q := fun x : ℝ => x - x₀
    (∫ x, c t x) = mass →
    mass ≠ 0 →
    Integrable (c t) →
    Integrable (fun x => c t x * q x) →
    Integrable (fun x => c t x * q x ^ 2) →
    Integrable (fun ξ => ω ξ * ξ) ν →
    Integrable (fun ξ => ω ξ * ξ ^ 2) ν →
    Integrable (fun p : ℝ × ℝ => interaction (c t) ω p.1 p.2 * q p.1 ^ 2)
      (volume.prod ν) →
    (∫ ξ, ω ξ * ξ ∂ν) = 0 →
    HasDerivAt (msd c mass x₀)
      ((∫ x, (∫ ξ, interaction (c t) ω x ξ ∂ν) * q x ^ 2) / mass) t →
    HasDerivAt (msd c mass x₀) (∫ ξ, ω ξ * ξ ^ 2 ∂ν) t := by
  sorry

end OMA.S_arxiv_2201_11146
