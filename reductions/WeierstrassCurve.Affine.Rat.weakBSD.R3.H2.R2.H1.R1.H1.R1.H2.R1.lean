import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H2_R1


-- Artin induction for a quadratic extension, at the level of Dirichlet coefficients.
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (K : Type) [Field K] [NumberField K] [Algebra ℚ K] (d : ℤ), Module.finrank ℚ K = 2 → d < 0 → (∃ r : K, r ^ 2 = (d : K)) →
  (fun n : ℕ => ((E.baseChange K).LFunction n : ℂ)) =
    LSeries.convolution (fun n : ℕ => (E.LFunction n : ℂ)) (fun n : ℕ => ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).LFunction n : ℂ))

-- Hasse's estimate gives absolute convergence for either rational factor.
def H2 : Prop := ∀ (W : WeierstrassCurve ℚ) (s : ℂ), 3 / 2 < s.re →
  LSeriesSummable (fun n : ℕ => (W.LFunction n : ℂ)) s

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1.H2 := by
  intro hcoeff hs E _ K _ _ _ d hK hd hr L V hL hV
  refine ⟨fun z => (hL.1 z).mul (hV.1 z), ?_⟩
  intro z hz
  rw [Pi.mul_apply, hL.2 z hz, hV.2 z hz]
  change LSeries (fun n : ℕ => (E.LFunction n : ℂ)) z *
    LSeries (fun n : ℕ => ((⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).LFunction n : ℂ)) z =
    LSeries (fun n : ℕ => ((E.baseChange K).LFunction n : ℂ)) z
  rw [hcoeff E K d hK hd hr, LSeries_convolution' (hs E z hz) (hs (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ) z hz)]

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R2_H1_R1_H1_R1_H2_R1
