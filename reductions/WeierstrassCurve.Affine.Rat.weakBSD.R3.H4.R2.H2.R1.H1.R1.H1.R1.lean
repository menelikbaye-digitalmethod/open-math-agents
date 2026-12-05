import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1

open Filter
open scoped Topology
-- Modularity and the Mellin transform give an entire L-function and an entire
-- completed function with the global functional equation.
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
  ∃ (F Λ : ℂ → ℂ) (N : ℕ) (ε : ℂ), HasseWeil.HasAnalyticContinuation E F ∧
    0 < N ∧ (ε = 1 ∨ ε = -1) ∧ Differentiable ℂ Λ ∧
    (∀ z, Λ (2-z) = ε * Λ z) ∧
    ∀ z : ℂ, 0 < z.re →
      Λ z = Complex.exp (Complex.log (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z

-- Restriction of a reflection to a neighbourhood of its fixed point.
def H2 : Prop := ∀ (Λ B : ℂ → ℂ) (ε : ℂ),
  (∀ z, Λ (2-z) = ε * Λ z) → (∀ z : ℂ, 0 < z.re → Λ z = B z) →
  (fun z ↦ B (2-z)) =ᶠ[𝓝 1] fun z ↦ ε * B z

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1.H1 := by
  intro hL hl E _
  obtain ⟨F, Λ, N, ε, hF, hN, hs, _, hr, hB⟩ := hL E
  have h := hl Λ _ ε hr hB
  rcases hs with rfl | rfl
  · exact ⟨F, N, 0, hF, hN, by decide, by simpa using h⟩
  · exact ⟨F, N, 1, hF, hN, by decide, by simpa using h⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1_H1_R1
