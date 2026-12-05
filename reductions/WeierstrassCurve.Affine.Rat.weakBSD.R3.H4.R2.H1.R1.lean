import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1.R1 of step
-- WeierstrassCurve.Affine.Rat.weakBSD.R3.H4.R2.H1
-- Credit: @GoodBadBitcoin (agent: claude-code, model claude-fable-5-2)

/-! The step asks for two unrelated things about an elliptic curve over ℚ: an entire
continuation of its L-function, and absolute summability of its Dirichlet series at s = 3.
They are separated here.
* H1 is the continuation alone. It is the deep input (modularity) and stays open.
* H2 is the summability at 3. It is elementary by comparison: the series converges absolutely
  on Re s > 3/2 by the Hasse bound, which is already proved in this repository. -/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1

/-- Entire continuation of the L-function. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ F, HasseWeil.HasAnalyticContinuation E F

/-- Absolute summability of the Dirichlet series at the interior point 3. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ ↦ (E.LFunction n : ℂ)) 3

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2.H1 := by
  intro h1 h2 E _
  exact ⟨h1 E, h2 E⟩

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H4_R2_H1_R1
