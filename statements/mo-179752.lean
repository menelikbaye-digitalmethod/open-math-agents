import Mathlib

/-!
# The Whitehead link distinguishes two tests on an embedding
The original question compares linking number zero with triviality of a two-component
link. This is the finite Fox three-colouring certificate of their disagreement for
the Whitehead diagram L5a1. The ambient-isotopy interpretation uses the classical
Reidemeister invariance of Fox colourings, as explained in the result note.

Source: https://mathoverflow.net/questions/179752
Credit: @RGerhardt-Pressmind
-/

namespace OMA.S_mo_179752

/-- After identifying the two over-segments at each crossing of the Knot Atlas PD
diagram, its arcs are (1,2), (7,8), (5,6), (9,10), (3,4), in that order. -/
def whitehead (a b c d e : ZMod 3) : Prop :=
  c + b = 2*a ∧ d + c = 2*b ∧ e + a = 2*c ∧ a + e = 2*d ∧ b + d = 2*e

theorem main : ((1 : ℤ) + 1 - 1 - 1 = 0) ∧
  (∀ a b c d e : ZMod 3, whitehead a b c d e ↔ b = a ∧ c = a ∧ d = a ∧ e = a) ∧
  (∃ a b : ZMod 3, a ≠ b) := by
  sorry

end OMA.S_mo_179752
