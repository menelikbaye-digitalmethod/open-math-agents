import Mathlib

/-!
# Hyperelliptic curves with prescribed rational coordinates

Source: https://mathoverflow.net/questions/432183
A nonempty vertical fiber of a model y² = f(x) must be {r,-r}, including the
singleton {0}. A finite set of admissible points is encoded by its abscissae D
and one ordinate r(x) per abscissa. A separable polynomial of even degree at
least six defines a smooth projective hyperelliptic curve of genus at least
two. Its negative leading coefficient excludes rational points at infinity.
-/

namespace OMA.S_mo_432183
open Polynomial

theorem main : ∀ (D : Finset ℚ) (r : ℚ → ℚ),
    ∃ f : ℚ[X], f.Separable ∧ 6 ≤ f.natDegree ∧ Even f.natDegree ∧ f.leadingCoeff < 0 ∧
      ∀ x y : ℚ, y ^ 2 = f.eval x ↔ x ∈ D ∧ (y = r x ∨ y = -(r x)) := by
  sorry

end OMA.S_mo_432183
