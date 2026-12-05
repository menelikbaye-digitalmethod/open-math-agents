import Mathlib
/-! # About the quantum spectrum of a certain potential
https://mathoverflow.net/questions/96170

The two sublevel compactness assertions on which the proposed spectral argument rests. The D-term is as displayed (not squared).
-/
namespace OMA.S_mo_96170
open MvPolynomial
noncomputable def U {m : ℕ} (n : ℕ) (G : MvPolynomial (Fin m) ℂ) (e r : ℝ) (σ : ℂ) (x : (Fin m → ℂ) × ℂ) : ℝ :=
  ‖eval x.1 G‖ ^ 2 + ‖x.2‖ ^ 2 * ∑ i, ‖eval x.1 (pderiv i G)‖ ^ 2 + e^2 / 2 * ((∑ i, ‖x.1 i‖ ^ 2) - (n : ℝ)^2 * ‖x.2‖ ^ 2 - r) + 2 * ‖σ‖ ^ 2 * ((∑ i, ‖x.1 i‖ ^ 2) + (n : ℝ)^2 * ‖x.2‖ ^ 2)

theorem main : ∀ (m n : ℕ), 0 < m → 0 < n → ∀ G : MvPolynomial (Fin m) ℂ, G ≠ 0 → G.IsHomogeneous n → (∀ s : Fin m → ℂ, eval s G = 0 → (∀ i, eval s (pderiv i G) = 0) → s = 0) → ∀ e : ℝ,
  (∀ (σ : ℂ) (E : ℝ), IsCompact {x | U n G e 0 σ x ≤ E}) ∧ (∀ (σ : ℂ), σ ≠ 0 → ∀ r : ℝ, r ≠ 0 → ∃ E₀ : ℝ, ∀ E < E₀, IsCompact {x | U n G e r σ x ≤ E}) := by sorry
end OMA.S_mo_96170
