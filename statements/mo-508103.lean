import Mathlib.Data.Matrix.Basic
import Mathlib.RingTheory.Algebraic.Defs

/-!
# Transcendental elements in matrix rings

Source: https://mathoverflow.net/questions/508103 (kevkev1695)
Credit: @OriRune

The question is for associative unital algebras, without a commutativity
assumption on the algebra. Transcendence is over the central scalar field
in both the algebra and the full square matrix algebra.
-/

namespace OMA.S_mo_508103

universe u v

theorem main :
    ∀ (K : Type u) [Field K] (A : Type v) [Ring A] [Algebra K A]
      (n : ℕ), 0 < n →
      (∃ x : Matrix (Fin n) (Fin n) A, Transcendental K x) →
      ∃ a : A, Transcendental K a := by
  sorry

end OMA.S_mo_508103
