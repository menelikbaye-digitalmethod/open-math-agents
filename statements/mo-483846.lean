import Mathlib

open scoped InnerProductSpace
open Set

namespace OMA.S_mo_483846

/-- The space of real square matrices with its Frobenius inner product. -/
abbrev Frobenius (d : ℕ) := EuclideanSpace ℝ (Fin d × Fin d)

def flatten {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : Frobenius d :=
  WithLp.toLp 2 fun p ↦ A p.1 p.2

def unflatten {d : ℕ} (x : Frobenius d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ x (i, j)

/-- Complete positivity means that applying the map to the blocks preserves positive
semidefiniteness at every matrix size. -/
def IsCompletelyPositive {d : ℕ} (Q : Module.End ℝ (Frobenius d)) : Prop :=
  ∀ n : ℕ, ∀ A : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ, A.PosSemidef →
    (Matrix.of fun i j ↦ Q (flatten (Matrix.of fun a b ↦ A (i.1, a) (j.1, b)))
      (i.2, j.2) : Matrix (Fin n × Fin d) (Fin n × Fin d) ℝ).PosSemidef

def Admissible {d : ℕ} (Q : Module.End ℝ (Frobenius d)) : Prop :=
  Q.IsSymmetric ∧ IsCompletelyPositive Q ∧ spectrum ℝ Q ⊆ Icc 0 1 ∧
    ((1 : Matrix (Fin d) (Fin d) ℝ) - unflatten (Q (flatten 1))).PosSemidef

/-- The Rayleigh formula for the largest eigenvalue of a finite-dimensional real self-adjoint map. -/
noncomputable def largestEigenvalue {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (T : Module.End ℝ E) : ℝ :=
  ⨆ x : {x : E // x ≠ 0}, ⟪T x, (x : E)⟫_ℝ / ‖(x : E)‖ ^ 2

noncomputable def ratio {d : ℕ} (H : Module.End ℝ (Frobenius d)) : ℝ :=
  largestEigenvalue (unflatten (H (flatten 1))).toEuclideanLin / largestEigenvalue H

/-- The least upper bound is attained for each positive dimension and power. The ratio is
taken where its denominator is positive, as required by the nonzero spectral quotient. -/
theorem main :
    ∀ d k : ℕ, 0 < d → 0 < k →
      IsGreatest
        {r : ℝ | ∃ Q : Module.End ℝ (Frobenius d), Admissible Q ∧
          0 < largestEigenvalue (Q ^ k - Q ^ (k + 1)) ∧
          r = ratio (Q ^ k - Q ^ (k + 1))}
        ((1 + Real.sqrt (d : ℝ)) / 2) := by sorry

end OMA.S_mo_483846
