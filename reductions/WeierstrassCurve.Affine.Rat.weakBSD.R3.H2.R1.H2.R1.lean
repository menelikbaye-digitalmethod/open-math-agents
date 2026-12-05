import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1.H2.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1.H2

/-!
# Algebraic-rank reduction for the analytic-rank-1 Gross–Zagier–Kolyvagin step

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R3.H2.R1.H2` (existence of a non-torsion rational
point when `meromorphicOrderAt L 1 = 1`) to the algebraic rank lower bound
`1 ≤ Module.finrank ℤ E.Point`, factoring out the module-theoretic criterion that any abelian group
of positive `ℤ`-finrank contains an element of infinite order.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1

/-- Any abelian group `A` of positive `ℤ`-finrank (`1 ≤ Module.finrank ℤ A`) contains an element
of infinite order. -/
def H1 : Prop :=
  ∀ (A : Type) [AddCommGroup A],
    1 ≤ Module.finrank ℤ A → ∃ P : A, ∀ n : ℕ, n ≠ 0 → n • P ≠ 0

/-- Analytic rank `1` implies positive algebraic rank (`1 ≤ Module.finrank ℤ E.Point`) for every
elliptic curve `E/ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L → meromorphicOrderAt L 1 = 1 →
    1 ≤ Module.finrank ℤ E.Point

theorem main : H1 → H2 →
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1.H2 := by
  intro hinf hrank E _ L hL hord
  exact hinf E.Point (hrank E L hL hord)

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R1_H2_R1
