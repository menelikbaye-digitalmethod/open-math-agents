import Mathlib

/-!
# Least-squares planes and principal axes of inertia

Source: https://mathoverflow.net/questions/334576

A plane is represented by a unit normal u and the offset d in the equation
u dot x = d. For a finite nonempty point cloud with unit masses, the set of
total least-squares fitting planes is exactly the set of planes through the
centroid whose normals are principal axes of largest moment of inertia.
This describes all minimizers, including repeated principal moments.
-/

namespace OMA.S_mo_334576

open scoped Matrix BigOperators

abbrev Vec₃ := Fin 3 → ℝ
abbrev Mat₃ := Matrix (Fin 3) (Fin 3) ℝ

noncomputable def centroid {n : ℕ} (p : Fin n → Vec₃) : Vec₃ :=
  (n : ℝ)⁻¹ • ∑ i, p i

noncomputable def scatter {n : ℕ} (p : Fin n → Vec₃) : Mat₃ :=
  ∑ i, Matrix.vecMulVec (p i - centroid p) (p i - centroid p)

noncomputable def inertia {n : ℕ} (p : Fin n → Vec₃) : Mat₃ :=
  (scatter p).trace • (1 : Mat₃) - scatter p

noncomputable def leastSquares {n : ℕ} (p : Fin n → Vec₃) (u : Vec₃) (d : ℝ) : ℝ :=
  ∑ i, (u ⬝ᵥ p i - d) ^ 2

def IsBestPlane {n : ℕ} (p : Fin n → Vec₃) (u : Vec₃) (d : ℝ) : Prop :=
  u ⬝ᵥ u = 1 ∧ ∀ (v : Vec₃) (b : ℝ), v ⬝ᵥ v = 1 →
    leastSquares p u d ≤ leastSquares p v b

theorem main : ∀ (n : ℕ) (p : Fin n → Vec₃) (u : Vec₃) (d : ℝ), 0 < n →
    (IsBestPlane p u d ↔
      u ⬝ᵥ u = 1 ∧ d = u ⬝ᵥ centroid p ∧
      ∃ ell : ℝ, inertia p *ᵥ u = ell • u ∧ (ell • (1 : Mat₃) - inertia p).PosSemidef) := by
  sorry

end OMA.S_mo_334576
