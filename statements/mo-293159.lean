import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# MO 293159, question (ii): traces of the cosecant Hankel matrix

Source: https://mathoverflow.net/questions/293159/eigenvalues-of-a-specific-hankel-matrix
Credit: @jiyongparkphysics

Set N = 2m and use zero-based indices. The matrix entry is the reciprocal of
sin(π(i+j+1/2)/N), exactly the entry in the question after changing indices.
The finite sine products determine a polynomial Q of degree at most m. The
coefficient of degree k in its negative logarithmic derivative gives the
trace of power k+1. This gives a closed formula independent of eigenvalues
and of any lower traces. The trace of the real matrix logarithm has a
separate product formula. The individual eigenvalues in question (i) are
outside the scope of this statement.
-/

namespace OMA.S_mo_293159

open Real

/-- With zero-based indices and N = 2m, this is π(i+1/4)/N. -/
noncomputable def angle (m : ℕ) (i : Fin m) : ℝ :=
  π * ((i.val : ℝ) + 1 / 4) / (2 * (m : ℝ))

/-- The real Hankel matrix in question (ii). -/
noncomputable def G (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j => 1 / sin (angle m i + angle m j)

/-- A sine product attached to a set of indices. An empty product is one. -/
noncomputable def weight {m : ℕ} (s : Finset (Fin m)) : ℝ :=
  (∏ i : s, 1 / sin (2 * angle m i.val)) *
    ∏ i : s, ∏ j : s, if i < j then
      (sin (angle m j.val - angle m i.val) / sin (angle m i.val + angle m j.val))^2 else 1

/-- The polynomial of signed subset sums, viewed as a formal power series. -/
noncomputable def Q (m : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun j => (-1 : ℝ)^j *
    ∑ s ∈ (Finset.univ : Finset (Fin m)).powersetCard j, weight s

open scoped Matrix.Norms.L2Operator in
theorem main : ∀ m : ℕ, 0 < m →
    (G m).PosDef ∧
    ((G m)^0).trace = (m : ℝ) ∧
    (∀ k : ℕ, ((G m)^(k+1)).trace =
      -PowerSeries.coeff k (PowerSeries.derivative ℝ (Q m) * (Q m)⁻¹)) ∧
    (CFC.log (G m)).trace = Real.log (weight (Finset.univ : Finset (Fin m))) := by
  sorry

end OMA.S_mo_293159
