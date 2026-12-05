import Mathlib

/-!
# MathOverflow 506999: Lipschitz tracial functional calculus for matrix sequences

Source: https://mathoverflow.net/questions/506999

The author's matrix formulation asks whether an assignment admitting bounded polynomial
approximation along every moment-convergent sequence can be matched asymptotically along
any one such sequence by another assignment that is uniformly Lipschitz in the normalized
Hilbert–Schmidt norm. An assignment has values in the input matrix algebra and is bounded
in the operator norm, uniformly over matrix sizes.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_506999

open Filter
open scoped Matrix.Norms.L2Operator

abbrev Mat (n : ℕ+) := Matrix (Fin n.val) (Fin n.val) ℂ

/-- Tuples of self-adjoint contractions in one full matrix algebra. -/
def MatrixTuple (k : ℕ) (n : ℕ+) :=
  {x : Fin k → Mat n // ∀ j, IsSelfAdjoint (x j) ∧ ‖x j‖ ≤ 1}

abbrev Assignment (k : ℕ) := ∀ n : ℕ+, MatrixTuple k n → Mat n
abbrev MatrixSequence (k : ℕ) := ℕ → Σ n : ℕ+, MatrixTuple k n

/-- The normalized trace and associated Hilbert–Schmidt norm. -/
noncomputable def traceNormed {n : ℕ+} (x : Mat n) : ℂ := Matrix.trace x / (n.val : ℂ)

noncomputable def normTwo {n : ℕ+} (x : Mat n) : ℝ :=
  Real.sqrt (traceNormed (star x * x)).re

/-- Evaluation of a noncommutative polynomial at a tuple of contractions. -/
noncomputable def evalPoly {k : ℕ} {n : ℕ+} (P : FreeAlgebra ℂ (Fin k))
    (x : MatrixTuple k n) : Mat n :=
  FreeAlgebra.lift ℂ x.val P

/-- The noncommutative polynomial moments have limits along the sequence. -/
def MomentsConverge {k : ℕ} (x : MatrixSequence k) : Prop :=
  ∀ P : FreeAlgebra ℂ (Fin k), ∃ z : ℂ,
    Tendsto (fun i => traceNormed (evalPoly P (x i).2)) atTop (nhds z)

/-- The set of operator norms attained by the assignment in all matrix sizes. -/
def assignmentNorms {k : ℕ} (f : Assignment k) : Set ℝ :=
  {r | ∃ (n : ℕ+) (x : MatrixTuple k n), r = ‖f n x‖}

/-- The two conditions defining assignments in the matrix formulation. -/
def IsAssignment {k : ℕ} (f : Assignment k) : Prop :=
  BddAbove (assignmentNorms f) ∧
  ∀ (x : MatrixSequence k), MomentsConverge x → ∀ ε > (0 : ℝ),
    ∃ Q : FreeAlgebra ℂ (Fin k),
      (∀ (n : ℕ+) (y : MatrixTuple k n), ‖evalPoly Q y‖ ≤ sSup (assignmentNorms f)) ∧
      limsup (fun i => normTwo (f (x i).1 (x i).2 - evalPoly Q (x i).2)) atTop ≤ ε

/-- A single Lipschitz constant for every matrix size. -/
def IsUniformlyLipschitz {k : ℕ} (g : Assignment k) : Prop :=
  ∃ C > (0 : ℝ), ∀ (n : ℕ+) (x y : MatrixTuple k n),
    normTwo (g n x - g n y) ≤ C * sSup (Set.range (fun j => normTwo (x.val j - y.val j)))

theorem main : ∀ (k : ℕ) (_ : 0 < k) (x : MatrixSequence k) (f : Assignment k),
    MomentsConverge x → IsAssignment f →
    ∃ g : Assignment k, IsAssignment g ∧ IsUniformlyLipschitz g ∧
      Tendsto (fun i => normTwo (f (x i).1 (x i).2 - g (x i).1 (x i).2)) atTop (nhds 0) := by
  sorry

end OMA.S_mo_506999
