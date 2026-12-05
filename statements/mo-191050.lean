import Mathlib

/-! # Testing positivity of a space of stress matrices
https://mathoverflow.net/questions/191050 -/
namespace OMA.S_mo_191050

/-- Stress-linear evaluation of the quadratic form of the Laplacian tensored with the spatial identity, expanded in node and spatial indices. -/
noncomputable def energy {n d : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (L : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ) (v : Fin n × Fin d → ℝ) : W →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, ∑ a : Fin d, (v (i,a) * v (j,a)) • ((Matrix.entryLinearMap ℝ ℝ i j).comp L)

theorem main : ∀ (n d s : ℕ), 0 < n → 0 < d → 1 < s →
    ∀ (W : Type) [AddCommGroup W] [Module ℝ W] (b : Module.Basis (Fin s) ℝ W)
      (V : Submodule ℝ (Fin n × Fin d → ℝ)) (R : Submodule ℝ (Fin n × Fin d → ℝ)), R ≤ V →
    ∀ L : W →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ,
      (∀ w i j, L w i j = L w j i) → (∀ w i, ∑ j, L w i j = 0) →
      ((∀ v ∈ V, ∃ w : W, 0 ≤ energy L v w ∧ (energy L v w = 0 → v ∈ R)) ↔
       (∀ v ∈ V, (∀ i, energy L v (b i) = 0) → v ∈ R)) := by sorry

end OMA.S_mo_191050
