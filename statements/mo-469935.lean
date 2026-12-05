import Mathlib
/-! # Regularity of solutions to an elliptic boundary value problem
Source: https://mathoverflow.net/questions/469935

Counterexample to the global integrability claim and the supremum estimate from
just the boundary and forcing data. The exterior is written in Euclidean
coordinates, with integer angular Sobolev norms given by rotation derivatives. -/
namespace OMA.S_mo_469935
open MeasureTheory Set
noncomputable section
abbrev E := EuclideanSpace ℝ (Fin 3)
def axis (i : Fin 3) : E := EuclideanSpace.single i 1
def lap (u : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin 3, deriv (fun t : ℝ => deriv (fun s : ℝ => u (x + (t + s) • axis i)) 0) 0
def rot (i j : Fin 3) (v : E → ℝ) (x : E) : ℝ :=
  fderiv ℝ v x (x i • axis j - x j • axis i)
def density : ℕ → (E → ℝ) → E → ℝ
  | 0, v, x => v x ^ 2
  | k + 1, v, x => v x ^ 2 + ∑ i : Fin 3, ∑ j : Fin 3, density k (rot i j v) x
def spherePoint (z φ : ℝ) : E := WithLp.toLp 2 ![Real.sqrt (1 - z ^ 2) * Real.cos φ, Real.sqrt (1 - z ^ 2) * Real.sin φ, z]
def angularSq (k : ℕ) (v : E → ℝ) : ℝ := ∫ z in (-1 : ℝ)..1, ∫ φ in (0 : ℝ)..(2 * Real.pi), density k v (spherePoint z φ)
def radial (u : E → ℝ) (j : ℕ) (r : ℝ) (x : E) : ℝ := iteratedDeriv j (fun t : ℝ => u (t • x)) r
def weightedSq (τ : ℝ) (k : ℕ) (v : ℝ → E → ℝ) (r : ℝ) : ℝ := r ^ (-2 * τ - 1) * angularSq k (v r)
def weightedMem (τ : ℝ) (k : ℕ) (v : ℝ → E → ℝ) : Prop := IntegrableOn (weightedSq τ k v) (Ici 1)
def weightedNorm (τ : ℝ) (k : ℕ) (v : ℝ → E → ℝ) : ℝ := Real.sqrt (∫ r in Ici (1 : ℝ), weightedSq τ k v r)
theorem main : ∀ k : ℕ, 2 ≤ k → ∀ δ ∈ Ioo (-1 : ℝ) 0,
    ∃ u F g : E → ℝ, ContDiff ℝ ⊤ u ∧ ContDiff ℝ ⊤ F ∧ ContDiff ℝ ⊤ g ∧
      (∀ x, 1 < ‖x‖ → lap u x = F x) ∧ (∀ x, ‖x‖ = 1 → u x = g x) ∧
      weightedMem (δ - 2) (k - 2) (radial F 0) ∧
      ¬ weightedMem δ k (radial u 0) ∧
      ∀ C : ℝ, 0 ≤ C → ∃ r : ℝ, 1 ≤ r ∧
        C * (weightedNorm (δ - 2) (k - 2) (radial F 0) + Real.sqrt (angularSq k g)) <
          r ^ (-δ) * Real.sqrt (angularSq k (radial u 0 r)) +
          r ^ (-δ + 1) * Real.sqrt (angularSq (k - 1) (radial u 1 r)) := by sorry
end
end OMA.S_mo_469935
