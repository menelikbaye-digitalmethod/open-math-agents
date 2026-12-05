import Mathlib

/-!
# Would this proof strategy work for proving the lonely runner conjecture?

Source: https://math.stackexchange.com/questions/1414857/would-this-proof-strategy-work-for-proving-the-lonely-runner-conjecture
Credit: @xor2k

The question (David von Rudisill, Math Stack Exchange 1414857) proposes to prove the lonely runner
conjecture through a stronger claim:
  Basically, my strategy is to prove a closely related conjecture using proof by induction. This
  conjecture is the equal distance runner conjecture (EDRC): At some time T_k, for k runners with
  random speeds running around a circle with circumference 1, the runners all become separated by
  distance 1 / k at the same time. This implies they all become lonely at time T_k.
and the title asks whether this strategy would work.

The answer of davidlowryduda (score 11, the only answer) settles it in the negative:
  The equidistant runner conjecture is false for 3 runners. For an explicit counterexample, look
  at a unit circle (radius 1) with three runner speeds 1, 2, and 4. [...] So there is never a case
  when these three runners are equidistant. [...] So no, this is not a good proof strategy for
  proving the lonely runner conjecture.
The hand argument in the answer (credited there to a comment of r.e.s.) subtracts the speed 1 and
works with the speeds 0, 1, 3; that shift is a proof step and is not used in the statement.

What is stated: the explicit counterexample of the answer, i.e. the EDRC of the question fails for
k = 3 runners with the speeds 1, 2, 4. The speeds 1, 2, 4 come from the answer, not from the
question; the question only formulates the EDRC for arbitrary speeds.

Conventions:
* The circle has circumference 1 (as in the question) and is the reals modulo 1; all runners start
  at the same point 0 at time 0 (the answer: all runners are at the starting line again), so the
  runner with speed v is at the point v * t modulo 1 at time t.
* The distance of two points x, y of the circle is the length of the shorter arc between them,
  `circDist x y = min (Int.fract (x - y)) (1 - Int.fract (x - y))`, which is the distance from
  x - y to the nearest integer; it depends only on x and y modulo 1.
* Three runners are separated by distance 1 / 3 when the three pairwise circle distances are all
  equal to 1 / 3 (for three points this is the same as being equally spaced on the circle).
* The time t ranges over all real numbers (in particular over all t > 0, the times meant by the
  question; at t = 0 the runners coincide).
-/

namespace OMA.S_mse_1414857

/-- The distance of the points `x` and `y` on the circle of circumference 1 (the reals modulo 1):
the length of the shorter arc, i.e. the distance from `x - y` to the nearest integer. -/
noncomputable def circDist (x y : ℝ) : ℝ :=
  min (Int.fract (x - y)) (1 - Int.fract (x - y))

/-- Three runners with speeds 1, 2, 4, starting together on a circle of circumference 1, are at no
time pairwise separated by distance 1 / 3. -/
theorem main :
    ¬ ∃ t : ℝ, circDist (1 * t) (2 * t) = 1 / 3 ∧ circDist (2 * t) (4 * t) = 1 / 3 ∧
      circDist (1 * t) (4 * t) = 1 / 3 := by
  sorry

end OMA.S_mse_1414857
