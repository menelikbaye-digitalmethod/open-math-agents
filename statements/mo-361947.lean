import Mathlib

/-!
# Principal eigenvalue of non self-adjoint elliptic operators on closed manifolds

Source: https://mathoverflow.net/questions/361947

Specialize the proposed assertion to closed Riemannian one-manifolds: disjoint
unions of `n` unit-length flat circles. Smooth functions and vector fields are
represented in covering coordinates by smooth 1-periodic functions on each
copy of ℝ. The Laplace–Beltrami operator is the second derivative in these
coordinates, and the drift is `X * u'`. A principal eigenvalue must be no
larger than any other real eigenvalue.
-/
namespace OMA.S_mo_361947
open scoped ContDiff

def SmoothPeriodic {n : ℕ} (u : Fin n → ℝ → ℝ) : Prop :=
  ∀ i, ContDiff ℝ ∞ (u i) ∧ Function.Periodic (u i) 1

noncomputable def ellipticOperator {n : ℕ} (X c u : Fin n → ℝ → ℝ) (i : Fin n) (x : ℝ) : ℝ :=
  -deriv (deriv (u i)) x + X i x * deriv (u i) x + c i x * u i x

def IsEigenfunction {n : ℕ} (X c : Fin n → ℝ → ℝ) (eigenvalue : ℝ)
    (u : Fin n → ℝ → ℝ) : Prop :=
  SmoothPeriodic u ∧ u ≠ 0 ∧
    ∀ i x, ellipticOperator X c u i x = eigenvalue * u i x

def IsEigenvalue {n : ℕ} (X c : Fin n → ℝ → ℝ) (eigenvalue : ℝ) : Prop :=
  ∃ u, IsEigenfunction X c eigenvalue u

def IsPrincipalEigenvalue {n : ℕ} (X c : Fin n → ℝ → ℝ) (eigenvalue : ℝ) : Prop :=
  IsEigenvalue X c eigenvalue ∧ ∀ μ, IsEigenvalue X c μ → eigenvalue ≤ μ

def UniqueUpToScaling {n : ℕ} (X c : Fin n → ℝ → ℝ) (eigenvalue : ℝ) : Prop :=
  ∀ u v, IsEigenfunction X c eigenvalue u → IsEigenfunction X c eigenvalue v →
    ∃ a : ℝ, v = fun i x => a * u i x

def HasSign {n : ℕ} (u : Fin n → ℝ → ℝ) : Prop :=
  (∀ i x, 0 ≤ u i x) ∨ (∀ i x, u i x ≤ 0)

theorem main :
    ∀ (n : ℕ) (X c : Fin n → ℝ → ℝ),
      SmoothPeriodic X → SmoothPeriodic c →
      (∀ i x, 0 ≤ c i x) → (∃ i x, c i x ≠ 0) →
      ∃ eigenvalue : ℝ, 0 < eigenvalue ∧
        IsPrincipalEigenvalue X c eigenvalue ∧
        ∃ u, IsEigenfunction X c eigenvalue u ∧ HasSign u ∧
          UniqueUpToScaling X c eigenvalue := by
  sorry

end OMA.S_mo_361947
