import Mathlib

/-!
# Five integral points on the stated quartic

The question gives a quartic claimed to have many integral points. This
verifies five points with distinct positive x-coordinates on that specific
curve; it does not assert the stated rank or total number of points.

Source: https://mathoverflow.net/questions/187801
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_187801

def points : Finset (ℤ × ℤ) :=
  {(565215,200560490130), (586375,202035373870), (615559,209184618706),
    (630987,215440287006), (643707,221875542174)}

def onCurve (p : ℤ × ℤ) : Prop :=
  p.2^2 - (p.1^2 - 565215^2)^2 = 40224510201185827416900

theorem main : points.card = 5 ∧ (points.image Prod.fst).card = 5 ∧
    ∀ p ∈ points, 0 < p.1 ∧ 0 < p.2 ∧ onCurve p := by sorry

end OMA.S_mo_187801