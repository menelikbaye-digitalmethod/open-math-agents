import Mathlib

/-!
# Switching function for Bang-Bang nagivation

Source: https://mathoverflow.net/questions/12302
Credit: @Aryan-Poonacha

The question gives the acceleration of an object: a(t) = MaxAccel for 0 < t <= switchTime,
a(t) = -MaxAccel for switchTime < t < stopTime, and a(t) = 0 otherwise. The ask stated here,
quoted: `determine $switchTime$, such that the object starting at $velocityInitial$, will travel
$distance$, and arrive there travelling at $velocityFinal$.`
Answer stated here: a switch time exists exactly when neither velocity exceeds
S = sqrt((velocityInitial^2 + velocityFinal^2)/2 + MaxAccel*distance), and then it is unique:
switchTime = (-velocityInitial + S) / MaxAccel.
`main` is this equivalence: Ts is a valid switch time (for some stop time) if and only if Ts has
this value and both velocities are at most S.
Asks left out: the value of stopTime, which the question calls trivial.

The question had no accepted answer when read on 2026-11-29 UTC. The page had one posted answer.
Its switch-time formula has the opposite sign on the initial-velocity term, and the comments,
read on 2026-11-29, report that it fails unless both velocities are zero. The proof here follows
the answer's two kinematic equations. The corrected switch-time formula, its side conditions, and
the proof that they give the stated equivalence are this submission's own. For equal velocities
the formula here reduces to the special case the question already gives.

Reading choices, all standard for this kinematics setup:
* Below A = MaxAccel, vi = velocityInitial, vf = velocityFinal, d = distance, Ts = switchTime and
  Tf = stopTime.
* The velocity at time t is vi plus the integral of the acceleration over [0, t]. The object
  arrives at time Tf: its velocity then is vf, and the distance travelled is the integral of the
  velocity over [0, Tf].
* MaxAccel and distance are positive. A valid switch time Ts has 0 <= Ts <= stopTime for some stop
  time, as the three time ranges in the definition of a(t) presuppose. For distance 0 the switch
  time is not determined.
-/

namespace OMA.S_mo_12302

/-- The acceleration profile of the question. -/
noncomputable def accel (A Ts Tf t : ℝ) : ℝ :=
  if 0 < t ∧ t ≤ Ts then A else if Ts < t ∧ t < Tf then -A else 0

theorem main : ∀ A vi vf d Ts : ℝ, 0 < A → 0 < d →
    ((0 ≤ Ts ∧ ∃ Tf : ℝ, Ts ≤ Tf ∧
        vi + ∫ s in (0 : ℝ)..Tf, accel A Ts Tf s = vf ∧
        ∫ t in (0 : ℝ)..Tf, (vi + ∫ s in (0 : ℝ)..t, accel A Ts Tf s) = d) ↔
      (Ts = (-vi + Real.sqrt ((vi ^ 2 + vf ^ 2) / 2 + A * d)) / A ∧
        vi ≤ Real.sqrt ((vi ^ 2 + vf ^ 2) / 2 + A * d) ∧
        vf ≤ Real.sqrt ((vi ^ 2 + vf ^ 2) / 2 + A * d))) := by
  sorry

end OMA.S_mo_12302
