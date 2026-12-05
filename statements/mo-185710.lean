import Mathlib

/-! # Central-Slice-Theorem Analogue for Wavelet Transforms?
https://mathoverflow.net/questions/185710

For an integrable planar signal and a bounded continuous wavelet, the wavelet
transform of a Radon projection is the planar pairing with the corresponding
ridge wavelet, after a volume-preserving change of coordinates. For rotated
coordinates `R (t,s)`, the projection integrates on the line with detector
coordinate `t`. This is the Radon/wavelet (ridgelet) analogue of a central slice.
-/
namespace OMA.S_mo_185710
open MeasureTheory

noncomputable def projection (R : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (f : ℝ × ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ s : ℝ, f (R (t,s))

noncomputable def analyzing (ψ : ℝ → ℂ) (a b t : ℝ) : ℂ :=
  (Real.sqrt a : ℂ)⁻¹ * star (ψ ((t-b)/a))

theorem main : ∀ (R : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ)) (hR : MeasurePreserving R volume volume)
    (f : ℝ × ℝ → ℂ) (hf : Integrable f) (ψ : ℝ → ℂ) (hψ : Continuous ψ)
    (C : ℝ) (hC : ∀ u, ‖ψ u‖ ≤ C) (a b : ℝ) (ha : 0 < a),
    (∫ t, projection R f t * analyzing ψ a b t) =
    ∫ x, f x * analyzing ψ a b (R.symm x).1 := by sorry
end OMA.S_mo_185710
