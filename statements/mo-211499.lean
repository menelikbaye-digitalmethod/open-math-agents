import Mathlib

/-!
# What dimension bound is known on the singular set of a linear combination of eigenfunctions of Laplacian?
[Source](https://mathoverflow.net/questions/211499)

On the flat n-torus T^n = (R / 2*pi*Z)^n (a smooth, closed, real-analytic Riemannian manifold
of dimension n >= 2), there exist two smooth non-constant eigenfunctions of the Laplacian with
distinct positive eigenvalues whose sum f = phi_1 + phi_2 is non-zero and has singular set
S = {p in T^n : f(p) = 0 and grad f(p) = 0} of Hausdorff dimension exactly n - 1 > n - 2,
disproving the conjectured bound dim_H(S) <= n - 2.
-/

namespace OMA.S_mo_211499

/-- The flat n-torus (R / 2*pi*Z)^n with its product metric. -/
abbrev Torus (n : ℕ) := Fin n → AddCircle (2 * Real.pi)

/-- The universal covering projection R^n -> T^n. -/
noncomputable def proj (n : ℕ) (x : Fin n → ℝ) : Torus n :=
  fun i => (x i : AddCircle (2 * Real.pi))

/-- The Euclidean Laplacian on R^n (pullback of the flat-torus Laplacian). -/
noncomputable def laplacian {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, iteratedDeriv 2 (fun t : ℝ => u (Function.update x i t)) (x i)

/-- A smooth non-zero eigenfunction of -Delta on T^n with eigenvalue lam. -/
def IsEigenfunction {n : ℕ} (φ : Torus n → ℝ) (lam : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (φ ∘ proj n) ∧
  (∃ p : Torus n, φ p ≠ 0) ∧
  ∀ x : Fin n → ℝ, laplacian (φ ∘ proj n) x = -lam * (φ ∘ proj n) x

/-- The singular set {p in T^n : f(p) = 0 and df(p) = 0} of a function f : T^n -> R. -/
def singularSet {n : ℕ} (f : Torus n → ℝ) : Set (Torus n) :=
  {p : Torus n | f p = 0 ∧ ∀ x : Fin n → ℝ, proj n x = p → fderiv ℝ (f ∘ proj n) x = 0}

theorem main : ∀ n : ℕ, 2 ≤ n →
    ∃ (φ₁ φ₂ : Torus n → ℝ) (μ₁ μ₂ : ℝ),
      0 < μ₁ ∧ 0 < μ₂ ∧ μ₁ ≠ μ₂ ∧
      IsEigenfunction φ₁ μ₁ ∧ IsEigenfunction φ₂ μ₂ ∧
      (∃ p : Torus n, φ₁ p + φ₂ p ≠ 0) ∧
      dimH (singularSet (fun p => φ₁ p + φ₂ p)) = ((n - 1 : ℕ) : ENNReal) ∧
      ((n - 2 : ℕ) : ENNReal) < dimH (singularSet (fun p => φ₁ p + φ₂ p)) := by
  sorry

end OMA.S_mo_211499
