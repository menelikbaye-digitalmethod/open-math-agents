import Mathlib
/-! # Invariance of dynamical system under a transformation
https://mathoverflow.net/questions/83764

In local coordinates, a state-dependent input matrix exists exactly when the
transformed velocity distribution is contained in the pushed-forward one.
No invertibility or regularity of the input matrix is stipulated.
-/
namespace OMA.S_mo_83764
abbrev Rn (n : ℕ) := Fin n → ℝ
theorem main : ∀ (n m : ℕ), 0 < n → 0 < m →
    ∀ (U V : Set (Rn n)), IsOpen U → IsOpen V →
    ∀ (ψ φ : Rn n → Rn n), Set.MapsTo ψ U V → Set.MapsTo φ V U →
    Set.LeftInvOn φ ψ U → Set.RightInvOn φ ψ V →
    ContDiffOn ℝ 1 ψ U → ContDiffOn ℝ 1 φ V →
    ∀ F : Rn n → Rn m →ₗ[ℝ] Rn n,
    (∃ M : Rn n → Rn m →ₗ[ℝ] Rn m, ∀ y ∈ U, ∀ u,
      F (ψ y) u = fderiv ℝ ψ y (F y (M y u))) ↔
    ∀ y ∈ U, LinearMap.range (F (ψ y)) ≤
      (LinearMap.range (F y)).map (fderiv ℝ ψ y).toLinearMap := by sorry
end OMA.S_mo_83764
