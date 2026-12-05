import Mathlib

/-!
# Root counts for a one-variable equation over F₇

For s = 1 and p = 7 in the question, this gives the exact number of
solutions for every nonzero parameter u. The set being counted is defined
by the equation in the question, not by the case formula.

Source: https://mathoverflow.net/questions/447507
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_447507

theorem main : ∀ u : ZMod 7, u ≠ 0 →
    (Finset.univ.filter (fun x : ZMod 7 => (1 - x) * (1 - x) = u * x)).card =
      if u = 3 then 1 else if u = 4 ∨ u = 6 then 2 else 0 := by sorry

end OMA.S_mo_447507