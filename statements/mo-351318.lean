import Mathlib

/-! Source: https://mathoverflow.net/questions/351318 -/

namespace OMA.S_mo_351318

open scoped BigOperators

/-- The quadratic objective with positive diagonal entries. -/
noncomputable def objective {n : ℕ} (a b x : Fin n → ℝ) : ℝ :=
  ∑ i, (a i * (x i) ^ 2 - 2 * b i * x i)

/-- The linear part of the change in objective in direction v. -/
noncomputable def linearChange {n : ℕ} (a b x v : Fin n → ℝ) : ℝ :=
  ∑ i, 2 * (a i * x i - b i) * v i

/-- The nonnegative solutions of the stated linear constraints. -/
def Feasible {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ) (x : Fin n → ℝ) : Prop :=
  E.mulVec x = f ∧ ∀ i, 0 ≤ x i

/-- A stationary point on its face, obtained by a linear system on the support. -/
def Candidate {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b x : Fin n → ℝ) : Prop :=
  Feasible E f x ∧
    ∀ v, E.mulVec v = 0 → (∀ i, x i = 0 → v i = 0) → linearChange a b x v = 0

/-- Solving the linear stationary equations on each face gives a finite list
from which an optimizer of the constrained diagonal quadratic can be selected. -/
theorem main : ∀ {m n : ℕ} (E : Matrix (Fin m) (Fin n) ℝ) (f : Fin m → ℝ)
    (a b : Fin n → ℝ),
    (∀ i, 0 < a i) → (∃ x, Feasible E f x) →
    (∃ x, Candidate E f a b x) ∧ {x | Candidate E f a b x}.Finite ∧
      ∀ x, (Feasible E f x ∧ ∀ y, Feasible E f y → objective a b x ≤ objective a b y) ↔
        (Candidate E f a b x ∧ ∀ y, Candidate E f a b y → objective a b x ≤ objective a b y) := by sorry

end OMA.S_mo_351318
