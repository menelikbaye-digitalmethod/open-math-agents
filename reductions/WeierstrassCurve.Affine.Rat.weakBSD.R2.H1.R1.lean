import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R2.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R2.H1
-- Credit: @Oceanswave

/-!
# Real-Valued Mellin Kernel Reduction of `Rat.weakBSD.R2.H1`

Eliminates the `WeakFEPair ℂ` structure, `IsStrongFEPair`, `HasseWeil.HasAnalyticContinuation`,
`Asymptotics.IsBigO`, and `Real.rpow` from `OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1`:
reduces constructing the self-dual real Mellin model to exhibiting a conductor `N > 0`, an
entire continuation `L : ℂ → ℂ`, a real-valued locally integrable kernel `f : ℝ → ℝ` with sign
`ε ∈ {1, -1}`, inversion law `f (1 / x) = ε * x ^ 2 * f x`, polynomial decay `|f x| * x ^ m ≤ C`
on `[1, ∞)`, and Mellin transform matching the completed L-function.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1

def H1 : Prop :=
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)) →
  (∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (L : ℂ → ℂ) (P : WeakFEPair ℂ),
      0 < N ∧ HasseWeil.HasAnalyticContinuation E L ∧ IsStrongFEPair P ∧
      P.k = 2 ∧ P.g = P.f ∧
      P.Λ = (fun s : ℂ ↦ Complex.exp (Complex.log (N : ℂ) * (s / 2)) *
        (Complex.Gammaℂ s / 2)) * L ∧
      ∀ t : ℝ, 0 < t → (P.f t).im = 0)

def H2 : Prop :=
  ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
    ∃ (N : ℕ) (L : ℂ → ℂ) (f : ℝ → ℝ) (ε : ℝ),
      0 < N ∧ (ε = 1 ∨ ε = -1) ∧
      Differentiable ℂ L ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s) ∧
      MeasureTheory.LocallyIntegrableOn f (Set.Ioi 0) ∧
      (∀ x : ℝ, 0 < x → f (1 / x) = ε * x ^ 2 * f x) ∧
      (∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x → |f x| * x ^ m ≤ C) ∧
      (∀ s : ℂ, mellin (fun t : ℝ ↦ (f t : ℂ)) s =
        Complex.exp (Complex.log (N : ℂ) * (s / 2)) * (Complex.Gammaℂ s / 2) * L s)

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2_H1_R1
