import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3
import Mathlib

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1

open WeierstrassCurve NumberField IsDedekindDomain
open scoped NumberField Classical
-- exact-bsd:Theorem 2.3 in the two rational eigenspaces.
def H1 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (L : ℂ → ℂ) (r : ℕ),
  HasseWeil.HasMeromorphicContinuation E L → r ≤ 1 → meromorphicOrderAt L 1 = r →
  Module.rank ℤ E.toAffine.Point = r

-- The two eigenspaces of a quadratic involution give the base-change rank formula.
def H2 : Prop := ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (d : ℤ) (K : Type)
  [Field K] [NumberField K] [DecidableEq K], d < 0 → Module.finrank ℚ K = 2 →
  (∃ r : K, r^2 = (d : K)) →
  Module.rank ℤ (E.baseChange K).toAffine.Point =
  Module.rank ℤ E.toAffine.Point + Module.rank ℤ (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ).toAffine.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.H2 := by
  intro hl hr E _ d L V hd _ hL h1 hV h0 K _ _ _ hdeg hs
  let D := (⟨0, d * E.b₂ / 4, 0, d ^ 2 * E.b₄ / 2, d ^ 3 * E.b₆ / 4⟩ : WeierstrassCurve ℚ)
  haveI : D.IsElliptic := OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3.twist_isElliptic E d hd.ne
  have he := hl E L 1 hL (by decide) (by simpa using h1)
  have hv := hl D V 0 hV (by decide) (by simpa using h0)
  have hk := hr E d K hd hdeg hs
  change Module.rank ℤ _ = Module.rank ℤ E.toAffine.Point + Module.rank ℤ D.toAffine.Point at hk
  apply Module.finrank_eq_of_rank_eq
  simpa using hk.trans (by rw [he, hv]; simp)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H3_R3_H2_R1
