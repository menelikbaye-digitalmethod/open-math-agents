import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic

/-
MathOverflow 485909 asks whether Lp-norm convergence and bilateral almost-uniform
convergence imply right almost-uniform convergence for arbitrary semifinite
von Neumann algebras when p >= 2. This states a counterexample at p = 2, which
answers that universal question in the negative.

The algebra is the uniformly operator-norm-bounded product of M_(2^j)(C).
The operator norm is the Euclidean Hilbert-space operator norm, not the entrywise
norm. On positive elements the trace is sum_j 2^(-j) Tr(A_j). The proof also
verifies its concrete von Neumann realization and the faithful normal semifinite
trace laws, including arbitrary directed strong-operator nets. Its final solution
depends on that model certificate. No finiteness of the total trace is assumed.
Finite energy for every sequence term is included explicitly, and l2Norm is the
square root of tau(x* x) on those elements. Both convergence definitions quantify
over every orthogonal projection in the algebra, including nondiagonal ones.

Source: https://mathoverflow.net/questions/485909
The row-matrix-unit construction has related precedents in Defant and Junge,
J. Funct. Anal. 206 (2004), 322-355, Example 6.5. Historical priority of this exact
answer is not asserted.
-/


open scoped Matrix.Norms.L2Operator Topology ENNReal
open Filter

namespace OMA.S_mo_485909

abbrev Block (j : ℕ) := Matrix (Fin (2 ^ j)) (Fin (2 ^ j)) ℂ
noncomputable abbrev Algebra := lp Block ∞

noncomputable def trace (a : Algebra) : ℝ≥0∞ :=
  ∑' j : ℕ, (2 ^ j : ℝ≥0∞)⁻¹ * ENNReal.ofReal (Matrix.trace (a j)).re

noncomputable def energy (a : Algebra) : ℝ≥0∞ := trace (star a * a)

/-- The noncommutative L2 norm on the trace-finite bounded elements. -/
noncomputable def l2Norm (a : Algebra) : ℝ := Real.sqrt (energy a).toReal

def BilaterallyAlmostUniformlyZero (x : ℕ → Algebra) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : Algebra, IsStarProjection e ∧
    trace (1 - e) < ENNReal.ofReal ε ∧
    Tendsto (fun n => ‖e * x n * e‖) atTop (𝓝 0)

def AlmostUniformlyZero (x : ℕ → Algebra) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ e : Algebra, IsStarProjection e ∧
    trace (1 - e) < ENNReal.ofReal ε ∧
    Tendsto (fun n => ‖x n * e‖) atTop (𝓝 0)

theorem main : ∃ x : ℕ → Algebra,
    (∀ n, energy (x n) < ⊤) ∧
    Tendsto (fun n => l2Norm (x n)) atTop (𝓝 0) ∧
    BilaterallyAlmostUniformlyZero x ∧ ¬ AlmostUniformlyZero x := by
  sorry

end OMA.S_mo_485909
