import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# A capacity-achieving channel partition cost can diverge at full support

Source: https://mathoverflow.net/questions/109658

The question reports a nearly constant plateau of the negative log of the
geometric mean of the capacity-achieving input weights. This example gives
an exact limitation on that observation. The cost is unbounded along a
one-parameter family of strictly positive invertible three-symbol channels,
even when the optimal input distribution has full support. In the source's
convention of treating diagonal entries as dependent, only two free
off-diagonal entries vary. The theorem does not quantify when a local
plateau occurs.
-/

open scoped BigOperators Matrix

namespace OMA.S_mo_109658

abbrev Symbol := Fin 3
abbrev Law := Symbol → ℝ
abbrev Channel := Matrix Symbol Symbol ℝ

def IsLaw (p : Law) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

noncomputable def entropy (p : Law) : ℝ := ∑ i, Real.negMulLog (p i)

noncomputable def output (W : Channel) (p : Law) : Law := fun j ↦ ∑ i, p i * W i j

noncomputable def mutualInformation (W : Channel) (p : Law) : ℝ :=
  entropy (output W p) - ∑ i, p i * entropy (W i)

noncomputable def negativeLogPartition (p : Law) : ℝ := -(∑ i, Real.log (p i)) / 3

noncomputable def family (a : ℝ) : Channel :=
  !![a / 2, (1 - a) / 2, 1 / 2;
    (1 - a) / 2, a / 2, 1 / 2;
    1 / 8, 1 / 8, 3 / 4]

noncomputable def symmetricInput (t : ℝ) : Law := ![(1 - t) / 2, (1 - t) / 2, t]

theorem main :
    ∀ M : ℝ, ∃ a t : ℝ, 1 / 2 < a ∧ a < 1 ∧ 0 < t ∧ t < 1 ∧
      (∀ i : Symbol, IsLaw (family a i) ∧ ∀ j : Symbol, 0 < family a i j) ∧
      (family a).det ≠ 0 ∧ IsLaw (symmetricInput t) ∧
      (∀ i : Symbol, 0 < symmetricInput t i) ∧
      (∀ p : Law, IsLaw p → mutualInformation (family a) p ≤
        mutualInformation (family a) (symmetricInput t)) ∧
      M < negativeLogPartition (symmetricInput t) := by
  sorry

end OMA.S_mo_109658
