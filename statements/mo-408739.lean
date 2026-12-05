import Mathlib

namespace OMA.S_mo_408739

-- Upper sheet of the hyperboloid in coordinates (time, x, y), based at (1, 0, 0).
-- A move is specified by its tangent vector transported back to the basepoint.
def origin : ℝ × ℝ × ℝ := (1, 0, 0)

noncomputable def stepLength (v : ℝ × ℝ) : ℝ :=
  Real.sqrt (v.1 ^ 2 + v.2 ^ 2)

-- The inverse of radial parallel transport takes v to the tangent vector
-- (d, v.1 + d * x / (time + 1), v.2 + d * y / (time + 1)).
noncomputable def step (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := stepLength v
  let d := p.2.1 * v.1 + p.2.2 * v.2
  if r = 0 then p else
    (Real.cosh r * p.1 + Real.sinh r * (d / r),
      Real.cosh r * p.2.1 + Real.sinh r * ((v.1 + d * p.2.1 / (p.1 + 1)) / r),
      Real.cosh r * p.2.2 + Real.sinh r * ((v.2 + d * p.2.2 / (p.1 + 1)) / r))

noncomputable def endpoint (moves : List (ℝ × ℝ)) : ℝ × ℝ × ℝ :=
  moves.foldl step origin

def transportedSum (moves : List (ℝ × ℝ)) : ℝ × ℝ :=
  ((moves.map Prod.fst).sum, (moves.map Prod.snd).sum)

-- The endpoint's time coordinate is the cosh of its distance from the origin.
theorem main :
    ∃ bound : ℝ → ℝ, ∀ moves : List (ℝ × ℝ),
      (endpoint moves).1 ≤ Real.cosh (bound (stepLength (transportedSum moves))) := by sorry

end OMA.S_mo_408739
