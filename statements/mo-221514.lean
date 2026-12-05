import Mathlib

/-! # Equations of the form ((Δ)^2 + λΔ + γ)(f) = 0
https://mathoverflow.net/questions/221514

`Spectral` records the compact Hodge spectral theorem in exactly the form needed on smooth forms: separating Fourier coefficients, diagonal action, and eigenforms for the listed eigenvalues. In the system U and V are the coexact and exact spaces; d and c are exterior derivative and codifferential restricted to them, so the two Laplacians are cd and dc.
-/
namespace OMA.S_mo_221514
structure Spectral {U : Type*} [AddCommGroup U] [Module ℝ U] (L : U →ₗ[ℝ] U) (I : Type*) (t : I → ℝ) where
  coeff : I → U →ₗ[ℝ] ℝ
  separates : ∀ u, u ≠ 0 → ∃ i, coeff i u ≠ 0
  diagonal : ∀ i u, coeff i (L u) = t i * coeff i u
  modes : ∀ i, ∃ u ≠ 0, L u = t i • u
  nonneg : ∀ i, 0 ≤ t i

theorem main : ∀ {U : Type*} [AddCommGroup U] [Module ℝ U] {I : Type*} (t : I → ℝ),
    (∀ (L : U →ₗ[ℝ] U), Spectral L I t → ∀ p q : ℝ,
      (∃ f ≠ 0, L (L f) + p • L f + q • f = 0) ↔ ∃ i, t i ^ 2 + p * t i + q = 0) ∧
    (∀ {V : Type*} [AddCommGroup V] [Module ℝ V] (d : U →ₗ[ℝ] V) (c : V →ₗ[ℝ] U), Spectral (c.comp d) I t → ∀ (a b : ℝ) (_ : a ≠ 0) (_ : b ≠ 0),
      (∃ u v, (u ≠ 0 ∨ v ≠ 0) ∧ c (d u) + a • u = (2 : ℝ) • c v ∧ d (c v) + b • v = (2 : ℝ) • d u) ↔ ∃ i, 0 < t i ∧ (t i + a) * (t i + b) = 4 * t i) := by sorry
end OMA.S_mo_221514
