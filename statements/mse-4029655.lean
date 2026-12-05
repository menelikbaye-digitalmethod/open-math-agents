import Mathlib

/-!
# Small question about the Lonely runner conjecture

Source: https://math.stackexchange.com/questions/4029655/small-question-about-the-lonely-runner-conjecture
Credit: @xor2k

The question (SweatyHeater, Math Stack Exchange 4029655, score 3) recalls the lonely runner
conjecture in this form:
  Consider k runners on a circular track of unit length. At t = 0, all runners are at the same
  position and start to run; the runners' speeds are pairwise distinct. A runner is said to be
  lonely at time t if they are at a distance of at least 1/k from every other runner at time t.
  The lonely runner conjecture states that each runner is lonely at some time.
and asks:
  I am asking myself if it would be enough to prove, that any runner with speed v=0 will always be
  lonely at some point in time. My thought process is that this would be enough because you can
  set the speed of every runner to 0 by subtracting the value of this specific speed from every
  speed of all the runners, and that should work because all the speed change by some constant.
  Is this correct or am I missing something?

The page has no answer; the question is settled in the comments, in the affirmative:
* Jean-Armand Moroni (comment, score 0): Yes, you are right. This is a well-known property of this
  problem, as you can see in most papers that talk about it. [...]
* leslie townes (comment, score 1): This type of idea appears to be the content of the observation
  on that page that in a reformulation of the problem, 'the runner to be lonely has zero speed.'
  This type of adjustment cannot set the speed of every runner to 0 because the speeds are assumed
  to be pairwise distinct; any given shift will only zero one of the velocities at a time.

What is stated: the reduction the question asks about, as an equivalence of two universally
quantified statements (neither of which is asserted; the conjecture itself is open):
* left: the lonely runner conjecture as recalled in the question (for every k and all pairwise
  distinct speeds, each runner is lonely at some time);
* right: the same only for runners of speed 0 (for every k and all pairwise distinct speeds, every
  runner whose speed is 0 is lonely at some time).
The direction right -> left is the question (it would be enough to prove ...); the direction
left -> right is the trivial specialisation and is included so that the statement says that the two
forms are the same conjecture. The answer yes comes from the comments, not from the question.

Conventions:
* The speeds are real numbers `v : Fin k → ℝ` (the question does not restrict them; the subtraction
  step of the question produces negative speeds, so signs are not restricted either), pairwise
  distinct: `Function.Injective v`. By pairwise distinctness at most one runner has speed 0.
* The track is the reals modulo 1; all runners start at the point 0 at time 0, so the runner with
  speed `v` is at the point `v * t` modulo 1 at time `t`.
* The distance of two points x, y of the track is the length of the shorter arc between them,
  `circDist x y = min (Int.fract (x - y)) (1 - Int.fract (x - y))`, which is the distance from
  x - y to the nearest integer.
* Runner i is lonely at time t when `1 / k ≤ circDist (v i * t) (v j * t)` for every j ≠ i, with k
  the number of runners, as in the question.
* The time ranges over the real numbers t ≥ 0 (the runners start at t = 0), the same on both sides.
  For k ≥ 2 nobody is lonely at t = 0; for k ≤ 1 the condition is empty.
-/

namespace OMA.S_mse_4029655

/-- The distance of the points `x` and `y` on the circular track of unit length (the reals modulo
1): the length of the shorter arc, i.e. the distance from `x - y` to the nearest integer. -/
noncomputable def circDist (x y : ℝ) : ℝ :=
  min (Int.fract (x - y)) (1 - Int.fract (x - y))

/-- Among `k` runners with speeds `v`, all starting at the same point at time 0, runner `i` is
lonely at time `t`: its distance to every other runner is at least `1 / k`. -/
def Lonely {k : ℕ} (v : Fin k → ℝ) (i : Fin k) (t : ℝ) : Prop :=
  ∀ j : Fin k, j ≠ i → 1 / (k : ℝ) ≤ circDist (v i * t) (v j * t)

/-- The lonely runner conjecture (each runner is lonely at some time, for all numbers of runners
and all pairwise distinct speeds) is equivalent to its special case for runners of speed 0. -/
theorem main :
    (∀ (k : ℕ) (v : Fin k → ℝ), Function.Injective v →
        ∀ i : Fin k, ∃ t : ℝ, 0 ≤ t ∧ Lonely v i t) ↔
    (∀ (k : ℕ) (v : Fin k → ℝ), Function.Injective v →
        ∀ i : Fin k, v i = 0 → ∃ t : ℝ, 0 ≤ t ∧ Lonely v i t) := by
  sorry

end OMA.S_mse_4029655
