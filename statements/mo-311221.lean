import Mathlib

namespace OMA.S_mo_311221

/-- Coordinate partial derivative on `ℝⁿ` (`Fin n → ℝ`). -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- A smooth Riemannian metric on an open set `U ⊆ ℝⁿ`: a smooth field of symmetric
positive-definite `n × n` matrices on `U`. -/
def IsSmoothRiemannianMetric {n : ℕ} (U : Set (Fin n → ℝ))
    (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsOpen U ∧
  (∀ i j : Fin n, ContDiffOn ℝ ⊤ (fun x => g x i j) U) ∧
  ∀ x ∈ U, (g x).transpose = g x ∧
    ∀ v : Fin n → ℝ, v ≠ 0 → 0 < ∑ i : Fin n, ∑ j : Fin n, v i * g x i j * v j

/-- Levi-Civita Christoffel symbols `Γᵏ_{ij}(x)` of a Riemannian metric `g` on `U ⊆ ℝⁿ`. -/
noncomputable def christoffel {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (k i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l : Fin n, (g x)⁻¹ k l *
    (partialDeriv i (fun y => g y j l) x +
     partialDeriv j (fun y => g y i l) x -
     partialDeriv l (fun y => g y i j) x)

/-- Quadratic form of the Riemannian Hessian `Hess_g(f)(x)(v, v) = g(∇_v ∇f, v)`. -/
noncomputable def riemHessian {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (x v : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    (partialDeriv i (partialDeriv j f) x -
      ∑ k : Fin n, christoffel g x k i j * partialDeriv k f x) * v i * v j

/-- Second-order truncated Taylor Hamiltonian on the tangent bundle `TU = U × ℝⁿ`:
`H(x, v) = f(x) + df(x)·v + (1/2) Hess_g(f)(x)(v, v)`. -/
noncomputable def taylorHam2 {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (f : (Fin n → ℝ) → ℝ) (p : (Fin n → ℝ) × (Fin n → ℝ)) : ℝ :=
  f p.1 + (∑ i : Fin n, partialDeriv i f p.1 * p.2 i) + (1 / 2 : ℝ) * riemHessian g f p.1 p.2

/-- Canonical symplectic 2-form `ω_g = -d(∑ g_{ij}(x) v_j dx_i)` on `TU = U × ℝⁿ` pulled back
from `T*U` via the musical isomorphism of the Riemannian metric `g`. -/
noncomputable def omegaG {n : ℕ} (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (x v dx dv δx δv : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n, g x i j * (dx i * δv j - dv j * δx i)) +
  (∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
    partialDeriv k (fun y => g y i j) x * v j * (dx i * δx k - dx k * δx i))

/-- MathOverflow #311221 (Periodic orbit for certain Hamiltonian on the tangent bundle):
Does there exist a Riemannian manifold `(M, g)` (modeled by a smooth Riemannian metric on an open
domain `U ⊆ ℝⁿ`) and a smooth function `f : U → ℝ` such that the Hamiltonian vector field on `TU`
associated with `H(x, v) = f(x) + df(x)·v + (1/2) Hess_g(f)(x)(v, v)` (with respect to the
canonical symplectic structure `ω_g` on `TU`) possesses a nontrivial periodic orbit? -/
theorem main :
    ∃ (n : ℕ) (U : Set (Fin n → ℝ))
      (g : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
      (f : (Fin n → ℝ) → ℝ)
      (x v dx dv : ℝ → Fin n → ℝ) (T : ℝ),
      0 < n ∧
      IsSmoothRiemannianMetric U g ∧
      ContDiffOn ℝ ⊤ f U ∧
      0 < T ∧
      (∀ t : ℝ, x t ∈ U) ∧
      (∀ t : ℝ, ∀ i : Fin n,
        HasDerivAt (fun s => x s i) (dx t i) t ∧
        HasDerivAt (fun s => v s i) (dv t i) t) ∧
      (∀ t : ℝ, ∀ δx δv : Fin n → ℝ,
        omegaG g (x t) (v t) (dx t) (dv t) δx δv =
          fderiv ℝ (taylorHam2 g f) (x t, v t) (δx, δv)) ∧
      (∀ t : ℝ, x (t + T) = x t ∧ v (t + T) = v t) ∧
      (∃ t₁ t₂ : ℝ, (x t₁, v t₁) ≠ (x t₂, v t₂)) := by
  sorry

end OMA.S_mo_311221
