import Mathlib

/-!
# Conditions on a $n\times n$ Hermitian matrix such that its extremal eigenvectors have equal magnitude entries

Source: https://mathoverflow.net/questions/286608
Credit: @marcusbuffett
-/

namespace OMA.S_mo_286608

open scoped BigOperators

open Matrix

def Flat {n : ℕ} (v : Fin (n + 1) → ℂ) : Prop :=
  ∀ i j, ‖v i‖ = ‖v j‖

/-- For each extreme eigenvalue, solve the linear system consisting of the
eigenvector equations and the normalization `v 0 = 1`. All eigenvectors at
that eigenvalue have equal coordinate magnitudes exactly when the system
has a unique solution and every coordinate of that solution has norm one. -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)
    (hA : A.IsHermitian),
    ∀ t : ℝ, (IsLeast (Set.range hA.eigenvalues) t ∨
      IsGreatest (Set.range hA.eigenvalues) t) →
      ((∀ v : Fin (n + 1) → ℂ, v ≠ 0 →
        A *ᵥ v = (t : ℂ) • v → Flat v) ↔
      (∃ v : Fin (n + 1) → ℂ, A *ᵥ v = (t : ℂ) • v ∧ v 0 = 1 ∧
        (∀ i, ‖v i‖ = 1) ∧ ∀ w : Fin (n + 1) → ℂ,
          A *ᵥ w = (t : ℂ) • w → w 0 = 1 → w = v)) := by
  sorry

end OMA.S_mo_286608
