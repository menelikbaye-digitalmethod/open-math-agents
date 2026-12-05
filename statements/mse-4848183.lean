import Mathlib

/-!
# Coverage of the 27 grid points by twelve segments

Source: https://math.stackexchange.com/questions/4848183
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

The question gives twelve segments and asks about optimality. We verify the
coverage part of the displayed construction: each point of the three by three
by three grid lies on at least one of the listed segments. The listed segments
include endpoints outside the box. Rational segment parameters certify coverage
also for the segments viewed in real three-dimensional space.
-/

namespace OMA.S_mse_4848183

abbrev Point := ℚ × ℚ × ℚ

def ends : Fin 12 → Point × Point :=
  ![((0,0,0),(0,4,0)), ((0,4,0),(2,0,2)),
    ((0,0,1),(0,2,1)), ((0,1,1),(2,1,1)),
    ((2,0,1),(2,2,1)), ((2,1,0),(2,1,2)),
    ((1,2,0),(1,0,0)), ((1,0,0),(2,2,2)),
    ((1,0,2),(1,2,2)), ((1,2,2),(2,0,0)),
    ((0,2,2),(0,-2,2)), ((0,-2,2),(2,2,0))]

def pointOn (i : Fin 12) (t : ℚ) : Point :=
  let (a,b) := ends i
  (a.1 + t*(b.1-a.1), a.2.1 + t*(b.2.1-a.2.1), a.2.2 + t*(b.2.2-a.2.2))

theorem main : ∀ x y z : Fin 3, ∃ i : Fin 12, ∃ t : ℚ,
    0 ≤ t ∧ t ≤ 1 ∧ pointOn i t = ((x.val : ℚ), (y.val : ℚ), (z.val : ℚ)) := by
  sorry

end OMA.S_mse_4848183