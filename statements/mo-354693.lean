import Mathlib

/-!
MathOverflow 354693. Continuity of the local spectral radius.
https://mathoverflow.net/questions/354693
Credit: @marcusbuffett

A sufficient condition is a left eigenfunctional at an eigenvalue of
modulus ‖T‖ which does not vanish at x. On the open complement of its
kernel the local spectral radius is constant, even for nonnormal T.
-/
namespace OMA.S_mo_354693
open Filter Topology

noncomputable def localRadius {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (T : H →L[ℂ] H) (x : H) : ℝ :=
  limsup (fun n : ℕ ↦ ‖(T : H → H)^[n] x‖ ^ ((n : ℝ)⁻¹)) atTop

theorem main : ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H →L[ℂ] H) (ℓ : H →L[ℂ] ℂ) (μ : ℂ), (∀ y, ℓ (T y) = μ * ℓ y) →
    ‖μ‖ = ‖T‖ → ∀ x, ℓ x ≠ 0 →
      localRadius T x = ‖T‖ ∧ ∀ z : ℕ → H, Tendsto z atTop (𝓝 x) →
        Tendsto (fun n ↦ localRadius T (z n)) atTop (𝓝 (localRadius T x)) := by sorry
end OMA.S_mo_354693
