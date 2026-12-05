import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A counterexample to norming by a subspace of equal dimension

Source: https://mathoverflow.net/questions/50156

Denis Serre describes an unsuccessful route to transposition identities for
ell-p singular values. That route would require every k-dimensional subspace
to admit a k-dimensional subspace of conjugate-norm test vectors that recovers
its norm by dual pairing. The conjectured property already fails for the
supremum norm in dimension three with k = 2. By dual homogeneity and symmetry,
the displayed dual supremum can be taken over the closed ell-one unit ball.
-/

namespace OMA.S_mo_50156

open scoped BigOperators

abbrev Vec := Fin 3 → ℝ

def testBall (W : Submodule ℝ Vec) : Set Vec :=
  {y | y ∈ W ∧ ∑ j, |y j| ≤ 1}

def pairing (x y : Vec) : ℝ := ∑ j, x j * y j

theorem main : ∀ V : Submodule ℝ Vec, Module.finrank ℝ V = 2 →
    ∃ W : Submodule ℝ Vec, Module.finrank ℝ W = 2 ∧
      ∀ x ∈ V, ‖x‖ = sSup (pairing x '' testBall W) := by
  sorry

end OMA.S_mo_50156
