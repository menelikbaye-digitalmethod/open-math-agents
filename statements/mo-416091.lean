import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Bounded replacements inside the generated von Neumann algebras

https://mathoverflow.net/questions/416091

The counterexample requested in the follow-up uses the trivial action of the
countable group ℤ on M₂(ℂ). The trace is the normalized matrix trace, the ambient
norm is the Euclidean operator norm, and the generated von Neumann algebra is
the commutant of the commutant of the generator and its adjoint.
-/

namespace OMA.S_mo_416091

open scoped Matrix.Norms.L2Operator

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def traceNorm (a : Mat) : ℝ :=
  Real.sqrt ((a * star a).trace.re / 2)

def generated (a : Mat) : Set Mat :=
  ({a, star a} : Set Mat).centralizer.centralizer

theorem main :
    ∃ (m n : Mat) (k : ℤ → Mat),
      (∃ ε : ℝ, ε < 1 ∧ ∀ g, traceNorm (m - k g * n) ≤ ε) ∧
      ¬ ∃ (k' : ℤ → Mat) (B : ℝ), ∀ g,
        k' g ∈ generated (k g) ∧ traceNorm (m - k' g * n) < 1 ∧ ‖k' g‖ ≤ B := by
  sorry

end OMA.S_mo_416091
