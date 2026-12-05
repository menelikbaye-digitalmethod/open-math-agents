import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1

/-! Separate the even Mordell–Weil rank parity test (root number +1) from the odd
Mordell–Weil rank parity test (root number -1), removing the rank sign factor from both. -/

-- Reduction WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2.R1 of step WeierstrassCurve.Affine.NumberField.weakBSD.R2.H2.R3.H1.R1.H2
-- Credit: @LiJiaHua1024

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1

open Filter
open scoped Topology

/-- For curves of even Mordell–Weil rank, the reflected central ratio has positive real part
arbitrarily close to the centre. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Even (Module.finrank ℤ E.Point) →
    ∃ᶠ t : ℝ in 𝓝[>] 0, 0 < (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re»

/-- For curves of odd Mordell–Weil rank, the reflected central ratio has negative real part
arbitrarily close to the centre. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    Odd (Module.finrank ℤ E.Point) →
    ∃ᶠ t : ℝ in 𝓝[>] 0, (L (1 - (t : ℂ)) / L (1 + (t : ℂ))).«re» < 0

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1.H2 := by
  intro h1 h2 K _ _ _ E _ L hL
  rcases Nat.even_or_odd (Module.finrank ℤ E.Point) with he | ho
  · have hpow : (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) = 1 := by
      rw [zpow_natCast]
      exact he.«neg_one_pow»
    exact (h1 K E L hL he).mono fun t ht ↦ by
      rw [hpow, one_mul]
      exact ht
  · have hpow : (-1 : ℂ) ^ (Module.finrank ℤ E.Point : ℤ) = -1 := by
      rw [zpow_natCast]
      exact ho.«neg_one_pow»
    exact (h2 K E L hL ho).mono fun t ht ↦ by
      rw [hpow, neg_one_mul, Complex.«neg_re», neg_pos]
      exact ht

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H1_R1_H2_R1
