import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Closure

/-!
# Closures of left and right invertible elements in a Banach algebra

Source: https://mathoverflow.net/questions/99815
Question by Qingping Zeng (MathOverflow, CC BY-SA).
Credit: @stevenraylee-art

The source asks whether the intersection of the closures of the left and right invertible
elements equals the closure of the invertible elements. Its final question, clarified by the
author in a comment, concerns arbitrary Banach algebras with identity.

We use the usual complex Banach-algebra convention for the scalar field, which the source
leaves implicit. The closures are taken in the norm topology. Left and right inverses belong
to the same algebra, and multiplication is not assumed commutative. The theorem states the
affirmative answer to the final question; bounded operators on a complex Banach space are
included as a particular unital Banach algebra.
-/

namespace OMA.S_mo_99815

/-- The norm-closure identity asked for arbitrary unital complex Banach algebras. -/
theorem main :
    ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A],
      closure {a : A | ∃ b : A, b * a = 1} ∩
          closure {a : A | ∃ b : A, a * b = 1} =
        closure {a : A | IsUnit a} := by
  sorry

end OMA.S_mo_99815
