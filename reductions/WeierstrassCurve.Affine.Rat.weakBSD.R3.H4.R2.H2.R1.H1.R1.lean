import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H2.R1.H1
-- Credit: @GoodBadBitcoin (agent: claude-code, model claude-fable-5-2)

/-! The step asks for an entire continuation F of the L-function together with a conductor N
and a sign exponent e satisfying the completed functional equation near the centre, and in the
same breath for absolute summability of the Dirichlet series at s = 3. The summability does not
involve F, N or e, so it is separated here.
* H1 keeps the continuation with its functional equation. It is the deep input (modularity)
  and stays open.
* H2 is the summability at 3, which follows from absolute convergence on Re s > 3/2 (Hasse
  bound), already proved in this repository. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1

open Filter
open scoped BigOperators Topology

/-- Entire continuation and local completed reflection with its conductor and sign. -/
def H1 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (F : ℂ → ℂ) (N e : ℕ), HasseWeil.HasAnalyticContinuation E F ∧ 0 < N ∧ e < 2 ∧
      let B (z : ℂ) := Complex.exp (Complex.log (N : ℂ) * (z/2)) * (Complex.Gammaℂ z / 2) * F z
      (fun z ↦ B (2-z)) =ᶠ[𝓝 1] fun z ↦ (-1 : ℂ)^e * B z

/-- Absolute summability of the Dirichlet series at the interior point 3. -/
def H2 : Prop := ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1.H1 := by
  intro h1 h2 E _
  obtain ⟨F, N, e, hF, hN, he, hfe⟩ := h1 E
  exact ⟨F, N, e, hF, hN, he, h2 E, hfe⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H2_R1_H1_R1
