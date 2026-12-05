import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3

-- Credit: @LiJiaHua1024

/-!
Separate the number-field BSD upper bound `rank E(K) ≤ ord_{s=1} L(E/K, s) + 1`
into three standard arithmetic regimes:
1. Analyticity at `s = 1` (`0 ≤ a`, ruling out poles of the Hasse–Weil L-function).
2. Low analytic order (`0 ≤ a ≤ 1`, the Gross–Zagier / Kolyvagin / Yuan–Zhang–Zhang regime).
3. Higher analytic order (`2 ≤ a`, the higher-rank BSD regime).
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1

/-- Analyticity at `s = 1`: the Hasse–Weil L-function has no pole at `s = 1`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a

/-- Low-order rank bound (`0 ≤ a ≤ 1`): the Gross–Zagier / Kolyvagin regime. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (0 : ℤ) ≤ a → a ≤ 1 →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

/-- Higher-order rank bound (`2 ≤ a`). -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∀ a : ℤ, meromorphicOrderAt L 1 = a → (2 : ℤ) ≤ a →
      (Module.finrank ℤ E.Point : ℤ) ≤ a + 1

theorem main : H1 → H2 → H3 →
    OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3.H3 := by
  intro hholo hlow hhigh K _ _ _ E _ L hL a ha
  have h0 : (0 : ℤ) ≤ a := hholo K E L hL a ha
  by_cases h1 : a ≤ 1
  · exact hlow K E L hL a ha h0 h1
  · exact hhigh K E L hL a ha (by omega)

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H2_R3_H3_R1
