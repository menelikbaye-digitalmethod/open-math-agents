import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1

/-! Separate the analytic rank one case (a single nontorsion rational point, as in Gross–Zagier
and Kolyvagin) from the higher analytic rank lower bound (n ≥ 2) on the Mordell–Weil rank. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2.R2 of step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H3.R1.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2

/-- Analytic rank one supplies a nontorsion rational point on the elliptic curve. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    meromorphicOrderAt L 1 = (1 : WithTop ℤ) →
      ∃ P : E.Point, ∀ m : ℤ, m ≠ 0 → m • P ≠ 0

/-- Higher positive analytic order (n ≥ 2) is bounded above by the Mordell–Weil rank. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ n : ℕ, 2 ≤ n → meromorphicOrderAt L 1 = (n : WithTop ℤ) →
      n ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL n hn horder
  by_cases h1n : n = 1
  · subst h1n
    obtain ⟨P, hP⟩ := h1 K E L hL (by simpa using horder)
    refine ⟨fun _ : Fin 1 ↦ P, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    rw [Fin.«sum_univ_one»] at hg
    have hg0 : g 0 = 0 := by
      by_contra hne
      exact hP (g 0) hne hg
    have hi : i = 0 := Fin.«eq_zero» i
    simpa [hi] using hg0
  · have h2n : 2 ≤ n := by omega
    exact exists_linearIndependent_of_le_finrank (h2 K E L hL n h2n horder)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H3_R1_H2_R2
