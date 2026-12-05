import Mathlib

/-!
Two independent endpoint traces on a compact Riemannian cylinder.
Source: https://mathoverflow.net/questions/203178
Credit: @RGerhardt-Pressmind

The compact base has an orthonormal Laplace eigenbasis, with a_j = sqrt(1+λ_j) ≥ 1. In that basis the H¹ cylinder energy and the pair of H^(1/2) boundary energies are the expressions below. A uniform estimate on every finite spectral truncation extends to their Hilbert completions. A uniform right inverse gives arbitrary, independent endpoint data. The abstraction over frequencies is stronger than restriction to Laplace eigenvalues.
-/
namespace OMA.S_mo_203178

open Finset MeasureTheory
noncomputable def bulk (a : ℝ) (u : ℝ → ℝ) : ℝ := ∫ t in (0:ℝ)..1, (deriv u t)^2 + (a*u t)^2
noncomputable def ends (a x y : ℝ) : ℝ := a*(x^2+y^2)
def regular (u : ℝ → ℝ) := ContDiff ℝ 1 u

theorem main : ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (a : Fin n → ℝ), (∀ j, 1 ≤ a j) →
  (∀ u : Fin n → ℝ → ℝ, (∀ j, regular (u j)) →
    (∑ j, ends (a j) (u j 0) (u j 1)) ≤ K*∑ j, bulk (a j) (u j)) ∧
  (∀ x y : Fin n → ℝ, ∃ u : Fin n → ℝ → ℝ, (∀ j, regular (u j) ∧ u j 0 = x j ∧ u j 1 = y j) ∧
    (∑ j, bulk (a j) (u j)) ≤ K*∑ j, ends (a j) (x j) (y j)) := by
  sorry

end OMA.S_mo_203178
