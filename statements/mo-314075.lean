import Mathlib

/-! # Conserved positive charge for a PDE
https://mathoverflow.net/questions/314075
-/
namespace OMA.S_mo_314075

noncomputable def Dx (U : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x t => deriv (fun ξ => U ξ t) x
noncomputable def Dt (U : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun x t => deriv (fun τ => U x τ) t
noncomputable def Dx2 (U : ℝ → ℝ → ℝ) := Dx (Dx U)
noncomputable def Dx3 (U : ℝ → ℝ → ℝ) := Dx (Dx2 U)
noncomputable def Dx4 (U : ℝ → ℝ → ℝ) := Dx (Dx3 U)

abbrev Jet := (Fin 4 → ℝ) × (Fin 4 → ℝ)
noncomputable def jet (U : ℝ → ℝ → ℝ) (x t : ℝ) : Jet :=
  (![U x t, Dx U x t, Dx2 U x t, Dx3 U x t],
   ![Dt U x t, Dx (Dt U) x t, Dx2 (Dt U) x t, Dx3 (Dt U) x t])

/-- Existence of the partial derivatives used in the balance law, with the usual equality of mixed partials. -/
def Regular (U : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t,
    HasDerivAt (fun τ => Dt U x τ) (Dt (Dt U) x t) t ∧
    HasDerivAt (fun τ => Dx2 U x τ) (Dx2 (Dt U) x t) t ∧
    HasDerivAt (fun ξ => Dt U ξ t) (Dx (Dt U) x t) x ∧
    HasDerivAt (fun ξ => Dx (Dt U) ξ t) (Dx2 (Dt U) x t) x ∧
    HasDerivAt (fun ξ => Dx2 U ξ t) (Dx3 U x t) x ∧
    HasDerivAt (fun ξ => Dx3 U ξ t) (Dx4 U x t) x

theorem main : ∀ m hbar : ℝ, 0 < m → 0 < hbar →
    ∃ p j : Jet → ℝ, ContDiff ℝ ⊤ p ∧ ContDiff ℝ ⊤ j ∧
      (∀ z, 0 ≤ p z) ∧ (∃ z w, p z ≠ p w) ∧
      ∀ U : ℝ → ℝ → ℝ, Regular U →
        (∀ x t, Dt (Dt U) x t = -(hbar^2 / (4*m^2)) * Dx4 U x t) →
        ∀ x t, deriv (fun τ => p (jet U x τ)) t + deriv (fun ξ => j (jet U ξ t)) x = 0 := by sorry
end OMA.S_mo_314075
