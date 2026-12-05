import Mathlib.Data.Nat.Totient
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Rat

/-!
# What (if anything) is the connection between the Feit-Higman Theorem and the regular plane tilings?

Source: https://mathoverflow.net/questions/307210 (GMB, 30 July 2018).
Credit: @yhay81

The question asks why triangles, squares and hexagons appear both as the only regular tilings
of the plane and in the Feit-Higman theorem. It is not a precise question, but the two comments
on it point to the same numbers through two precise facts, and those are stated here:

* the first comment: Euler's totient `φ(n)` equals `2` if and only if `n` is `3`, `4` or `6`
  (so only the 3rd, 4th and 6th roots of unity generate quadratic extensions);
* the second comment: for positive integers `p` and `q`, `1/p + 1/q = 1/2` holds exactly
  for `(p, q) = (3, 6), (4, 4), (6, 3)` (the condition the comment gives for the small
  cancellation condition `C(p)-T(q)`; it is also the angle condition for a regular tiling
  of the plane by `p`-gons meeting `q` at each vertex).

Not stated here: any unified principle behind the Feit-Higman theorem, which is what the
question asks for and which neither comment supplies.
-/

namespace OMA.S_mo_307210

theorem main :
    (∀ n : ℕ, n.totient = 2 ↔ n = 3 ∨ n = 4 ∨ n = 6) ∧
      ∀ p q : ℕ, 0 < p → 0 < q →
        ((1 : ℚ) / p + 1 / q = 1 / 2 ↔ (p = 3 ∧ q = 6) ∨ (p = 4 ∧ q = 4) ∨ (p = 6 ∧ q = 3)) := by
  sorry

end OMA.S_mo_307210
