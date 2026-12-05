import Mathlib

/-! Source: https://mathoverflow.net/questions/26365 -/

open Filter Topology

namespace OMA.S_mo_26365

noncomputable def jacobi {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (b x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => (b i - ∑ j ∈ Finset.univ.erase i, A i j * x j) / A i i

def projection {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := fun i => max (x i) 0

def convergesFrom {n : ℕ} (step : (Fin n → ℝ) → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  ∃ y : Fin n → ℝ, Tendsto (fun k : ℕ => step^[k] x) atTop (𝓝 y)

/-- Does convergence of ordinary Jacobi iteration from every start carry
over to Jacobi iteration with a coordinatewise projection onto the orthant? -/
theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (b : Fin n → ℝ),
    (∀ i, A i i ≠ 0) →
    (∀ x, convergesFrom (jacobi A b) x) →
    ∀ x, (∀ i, 0 ≤ x i) → convergesFrom (projection ∘ jacobi A b) x := by sorry

end OMA.S_mo_26365
