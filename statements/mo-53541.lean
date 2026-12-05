import Mathlib

namespace OMA.S_mo_53541

def sampleSize : Fin 3 → ℕ := ![50, 20, 100]

abbrev Obs := (g : Fin 3) × Fin (sampleSize g)

noncomputable def share : Fin 3 → ℝ := ![1 / 8, 2 / 8, 5 / 8]

noncomputable def weight (g : Fin 3) : ℝ := share g / sampleSize g

noncomputable def loss {p : ℕ} (x : Obs → (Fin p → ℝ) →ₗ[ℝ] ℝ)
    (y : Obs → ℝ) (b : Fin p → ℝ) : ℝ :=
  ∑ i : Obs, weight i.1 * (y i - x i b) ^ 2

theorem main : (∀ g : Fin 3, (∑ _ : Fin (sampleSize g), weight g) = share g) ∧
    ∀ (p : ℕ) (x : Obs → (Fin p → ℝ) →ₗ[ℝ] ℝ) (y : Obs → ℝ),
      ∃ b : Fin p → ℝ, ∀ c : Fin p → ℝ, loss x y b ≤ loss x y c := by
  sorry

end OMA.S_mo_53541
