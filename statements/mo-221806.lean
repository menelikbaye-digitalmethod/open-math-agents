import Mathlib

/-!
# Do superelastic point balls on a line necessarily stop colliding?

Source: https://mathoverflow.net/questions/221806
Credit: @t1c1

A stray ball with speed 1 is shot into resting balls; all masses are equal and every collision
reverses the relative velocity in the center of mass frame and multiplies it by `α > 1`. For `d = 1`
(point balls) the asker writes that it is unclear whether the balls necessarily ever stop bouncing.
`main` states that they do, in the special case of two resting balls: for every `α > 1` and every
placement, after finitely many collisions no adjacent pair approaches. Ball `0` starts left of the
resting balls `1, 2` with velocity 1; `after α s k` is the state after `k` collisions, `none` = stopped.
-/

namespace OMA.S_mo_221806

/-- Velocities after balls `0` and `1` (equal masses) collide with coefficient of restitution `α`:
in the center of mass frame their relative velocity is reversed and multiplied by `α`. -/
noncomputable def bounce01 (α : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(v 0 + v 1) / 2 - α * (v 0 - v 1) / 2, (v 0 + v 1) / 2 + α * (v 0 - v 1) / 2, v 2]

/-- Velocities after balls `1` and `2` collide, by the same rule. -/
noncomputable def bounce12 (α : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![v 0, (v 1 + v 2) / 2 - α * (v 1 - v 2) / 2, (v 1 + v 2) / 2 + α * (v 1 - v 2) / 2]

/-- One collision of three point balls on a line, balls `0, 1, 2` from left to right, state
(positions, velocities). The balls move freely until the first collision of an approaching
adjacent pair, which then bounces. The value is `none` when no adjacent pair approaches, so no
collision ever happens again. A simultaneous triple collision is resolved as pair `0, 1` first. -/
noncomputable def step (α : ℝ) (s : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    Option ((Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  let x := s.1
  let v := s.2
  let t0 := (x 1 - x 0) / (v 0 - v 1)
  let t1 := (x 2 - x 1) / (v 1 - v 2)
  if v 1 < v 0 ∧ (v 1 ≤ v 2 ∨ t0 ≤ t1) then
    some (fun j => x j + t0 * v j, bounce01 α v)
  else if v 2 < v 1 then
    some (fun j => x j + t1 * v j, bounce12 α v)
  else none

/-- The state after `k` collisions, or `none` if the collisions stopped before that. -/
noncomputable def after (α : ℝ) (s : (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    ℕ → Option ((Fin 3 → ℝ) × (Fin 3 → ℝ))
  | 0 => some s
  | k + 1 => (after α s k).bind (step α)

theorem main : ∀ α : ℝ, 1 < α → ∀ x : Fin 3 → ℝ, x 0 < x 1 → x 1 < x 2 →
    ∃ k, after α (x, ![1, 0, 0]) k = none := by
  sorry

end OMA.S_mo_221806
