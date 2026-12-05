import Mathlib

/-!
# A square product from a tensor-square decomposition
The question observes, for the representation of dimension 128 of D8 (the
half-spin-like irrep 1*lambda_8), that 128^2 = 6435 + 8008 + 1820 + 120 + 1 and that
3 * (128 + 2) * 128 * 6435 * 8008 * 1820 * 120 = 749548800^2, and, for E8, that
248^2 = 1 + 248 + 3875 + 27000 + 30380 and the analogous product with
(248 + 2) is the square of 12108600000.

This file formalizes only these two explicit numerical special cases (the
D8 case and the E8 case); the general conjecture and the Vogel-plane
explanation are not formalized. In the E8 case the question prints the
dimension 3875 as 3785; the dimension decomposition requires 3875, which is used.

Source: https://mathoverflow.net/questions/130830

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_130830

theorem main :
    (128 ^ 2 = 6435 + 8008 + 1820 + 120 + 1 ∧
      3 * (128 + 2) * 128 * 6435 * 8008 * 1820 * 120 = 749548800 ^ 2) ∧
    (248 ^ 2 = 3875 + 27000 + 30380 + 248 + 1 ∧
      3 * (248 + 2) * 248 * 248 * 3875 * 27000 * 30380 = 12108600000 ^ 2) := by sorry

end OMA.S_mo_130830
