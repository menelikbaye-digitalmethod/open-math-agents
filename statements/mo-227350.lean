import Mathlib
/-! # A variational problem related to weighted logarithmic capacity
https://mathoverflow.net/questions/227350
-/
namespace OMA.S_mo_227350
/-- Weyl product for the Schur polynomial of shape (n,n-1,...,1), including the determinant twist. -/
noncomputable def staircase {n : ℕ} (x : Fin n → ℂ) : ℂ :=
  (∏ i, x i) * ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2), (x p.1 + x p.2)
theorem main : ∀ (n : ℕ), 2 ≤ n → ∀ x : Fin n → ℂ, (∀ i, ‖x i‖ = 1) → (∑ i, x i) = 0 →
  ‖staircase x‖ ^ 2 ≤ ‖staircase (fun _ : Fin n => 1)‖ := by sorry
end OMA.S_mo_227350
