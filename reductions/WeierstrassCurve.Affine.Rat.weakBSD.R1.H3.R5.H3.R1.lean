import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H3.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H3

/-!
# Completed Hasse–Weil Functional Equation and Constant Root Number Bridge

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H3` (which asks for an ad-hoc continuous
ratio function `w : ℂ → ℂ` with `L z = w z * L (2 - z)` near `z = 1` and `w 1 = (-1) ^ b`) to the
canonical completed functional equation `Λ(z) = ε * Λ(2 - z)` for `Λ(z) = N^(z/2) (2π)^(-z) Γ(z) L(z)`
with a constant root number `ε : ℂ`:

* `H1`: for any positive conductor `N : ℕ`, constant root number `ε : ℂ`, and function `L : ℂ → ℂ`
  satisfying the completed functional equation near `z = 1`, dividing by the nonvanishing Gamma
  factor `γ z = N^(z/2) (2π)^(-z) Γ(z)` produces `w z = ε * γ (2 - z) / γ z` with
  `ContinuousAt w 1`, `w 1 = ε`, and `L z = w z * L (2 - z)` on a neighborhood of `1`.
* `H2`: existence of a positive conductor `N`, constant root number `ε`, and meromorphic
  continuation `L` analytic at `1` satisfying the completed functional equation near `1` and the
  Dokchitser–Dokchitser 2-parity identity `ε = (-1) ^ b`.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H3_R1

/-- Dividing the completed functional equation `Λ(z) = ε * Λ(2 - z)` near `z = 1` by the
nonvanishing Gamma factor yields a continuous ratio function `w` with `w 1 = ε`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (ε : ℂ) (L : ℂ → ℂ), 0 < N →
    (∀ᶠ z : ℂ in nhds (1 : ℂ),
      (N : ℂ) ^ (z / 2) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * L z =
      ε * ((N : ℂ) ^ ((2 - z) / 2) * (2 * (Real.pi : ℂ)) ^ (-(2 - z)) *
        Complex.Gamma (2 - z) * L (2 - z))) →
    ∃ w : ℂ → ℂ, ContinuousAt w 1 ∧ w 1 = ε ∧
      ∀ᶠ z : ℂ in nhds (1 : ℂ), L z = w z * L (2 - z)

/-- Analytic continuation at `s = 1`, completed modular functional equation with positive conductor
`N` and constant root number `ε`, and Dokchitser–Dokchitser 2-parity `ε = (-1) ^ b`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    let D : ℕ → ℕ := fun n ↦
      Nat.card (E.Point ⧸ (nsmulAddMonoidHom (2 ^ n) : E.Point →+ E.Point).range)
    let s : ℕ → ℕ := fun n ↦ Nat.card {x : E.tateShafarevich // (2 ^ n : ℕ) • x = 0}
    ∃ (N : ℕ) (ε : ℂ) (L : ℂ → ℂ), 0 < N ∧
      HasseWeil.HasMeromorphicContinuation E L ∧ AnalyticAt ℂ L 1 ∧
      (∀ᶠ z : ℂ in nhds (1 : ℂ),
        (N : ℂ) ^ (z / 2) * (2 * (Real.pi : ℂ)) ^ (-z) * Complex.Gamma z * L z =
        ε * ((N : ℂ) ^ ((2 - z) / 2) * (2 * (Real.pi : ℂ)) ^ (-(2 - z)) *
          Complex.Gamma (2 - z) * L (2 - z))) ∧
      ∀ b : ℕ, (∃ N₀, ∀ n, N₀ ≤ n → D n * s n ≠ 0 ∧ D (n + 1) * s (n + 1) = 2 ^ b * (D n * s n)) →
        ε = (-1 : ℂ) ^ b

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5.H3 := by
  intro hbridge hmod E _
  obtain ⟨N, ε, L, hN, hMero, hAn, hfe, hpar⟩ := hmod E
  obtain ⟨w, hwCont, hw1, hwfe⟩ := hbridge N ε L hN hfe
  refine ⟨L, w, hMero, hAn, hwCont, hwfe, fun b hstab => ?_⟩
  rw [hw1]
  exact hpar b hstab

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H3_R1
