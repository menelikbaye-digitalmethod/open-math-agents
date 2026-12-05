import Mathlib
/-! # Mathematical pendulum and complex projective space
https://mathoverflow.net/questions/374386

In oscillator units the complex phase coordinate is q-ip, the flow is
multiplication by exp(it), and the energy is half the squared norm.
We use the homogeneous-coordinate formula for the Fubini–Study form.
-/
namespace OMA.S_mo_374386
abbrev V (n : ℕ) := EuclideanSpace ℂ (Fin (n+1))
/-- Pullback of the Fubini–Study form in homogeneous coordinates. -/
noncomputable def fs {n} (z u v : V n) : ℝ :=
  (inner ℂ u v / (‖z‖ : ℂ)^2 - inner ℂ u z * inner ℂ z v / (‖z‖ : ℂ)^4).im

theorem main : ∀ (n : ℕ) (r : ℝ) (hr : 0 < r),
  (∀ L : Projectivization ℂ (V n), ∃ (z : V n) (hz : z ≠ 0), ‖z‖ = r ∧ Projectivization.mk ℂ z hz = L) ∧
  (∀ (z w : V n) (hz : z ≠ 0) (hw : w ≠ 0), ‖z‖ = r → ‖w‖ = r →
    (Projectivization.mk ℂ z hz = Projectivization.mk ℂ w hw ↔ ∃ t : ℝ, Complex.exp (t * Complex.I) • w = z)) ∧
  (∀ z u v : V n, ‖z‖ = r → (inner ℂ z u).re = 0 → (inner ℂ z v).re = 0 →
    (inner ℂ u v).im = r^2 * fs z u v) := by sorry
end OMA.S_mo_374386
