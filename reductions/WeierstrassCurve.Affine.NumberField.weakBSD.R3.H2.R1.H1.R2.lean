import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1

-- Credit: @Oceanswave

/-!
# Completed `L`-Function Functional-Equation Bridge for Weak BSD Parity Reflection

`WeierstrassCurve.Affine.NumberField.weakBSD.R3.H2.R1.H1` asks that for every elliptic curve
`E` over a number field `K` and every meromorphic continuation `L` of `E.LSeries`, there exists
a factor `u : ℂ → ℂ` continuous at `1` with `u 1 = (-1) ^ Module.finrank ℤ E.Point` such that
`L (2 - z) = u z * L z` on a punctured neighborhood `𝓝[≠] 1`.

In the classical Hasse–Weil conjecture, this local reflection law arises directly from the
functional equation of the completed `L`-function
`Λ(z) = c ^ (-z) * Γ(z) ^ [K : ℚ] * L(z)` (`c > 0`): dividing `Λ(2 - z) = w * Λ(z)` by the
archimedean factor `c ^ (-(2 - z)) * Γ(2 - z) ^ [K : ℚ]` yields
`u(z) = w * c ^ (2 - 2 * z) * (Γ(z) / Γ(2 - z)) ^ [K : ℚ]`, which is continuous at `z = 1`
(since `Γ(1) = 1 ≠ 0`) and satisfies `u 1 = w`:
* `H1`: **Completed-to-Uncompleted Functional-Equation Bridge**: any local completed functional
  equation `c ^ (-(2 - z)) * Γ(2 - z) ^ d * L (2 - z) = w * (c ^ (-z) * Γ(z) ^ d * L z)`
  (`c > 0`) on `𝓝[≠] 1` produces `u` continuous at `1` with `u 1 = w` and `L (2 - z) = u z * L z`.
* `H2`: **Completed Hasse–Weil Functional Equation with Algebraic Parity Root Number**:
  existence of `c > 0` such that `Λ(2 - z) = (-1) ^ Module.finrank ℤ E.Point * Λ(z)` on `𝓝[≠] 1`.
-/

namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2

/-- Dividing a local completed functional equation `Λ(2 - z) = w * Λ(z)` (with archimedean factor
`c ^ (-z) * Γ(z) ^ d`, `c > 0`) produces a continuous reflection factor `u` at `1` with `u 1 = w`. -/
def H1 : Prop :=
  ∀ (c : ℝ) (d : ℕ) (w : ℂ) (L : ℂ → ℂ), 0 < c →
    (∀ᶠ z : ℂ in nhdsWithin 1 {1}ᶜ,
      (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ d * L (2 - z) =
        w * ((c : ℂ) ^ (-z) * Complex.Gamma z ^ d * L z)) →
    ∃ u : ℂ → ℂ, ContinuousAt u 1 ∧ u 1 = w ∧
      ∀ᶠ z : ℂ in nhdsWithin 1 {1}ᶜ, L (2 - z) = u z * L z

/-- Local completed functional equation near `s = 1` with root number equal to the algebraic
rank parity `(-1) ^ Module.finrank ℤ E.Point`. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]
    (E : WeierstrassCurve.Affine K) [E.IsElliptic] (L : ℂ → ℂ),
    HasseWeil.HasMeromorphicContinuation E L →
    ∃ c : ℝ, 0 < c ∧
      ∀ᶠ z : ℂ in nhdsWithin 1 {1}ᶜ,
        (c : ℂ) ^ (-(2 - z)) * Complex.Gamma (2 - z) ^ Module.finrank ℚ K * L (2 - z) =
          (-1 : ℂ) ^ Module.finrank ℤ E.Point *
            ((c : ℂ) ^ (-z) * Complex.Gamma z ^ Module.finrank ℚ K * L z)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1.H1 := by
  intro h1 h2 K _ _ _ E _ L hL
  obtain ⟨c, hc, hfe⟩ := h2 K E L hL
  exact h1 c (Module.finrank ℚ K) ((-1 : ℂ) ^ Module.finrank ℤ E.Point) L hc hfe

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H2_R1_H1_R2
