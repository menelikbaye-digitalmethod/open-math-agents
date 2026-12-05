import Mathlib

/-!
# Lattice radial-step (ratchet) spirals (Question Q1, in the form resolved in the Addendum)

Source: https://mathoverflow.net/questions/145963
Credit: @isaiahadams7

The post asks:
'Define a curve, a ratchet spiral, $S(r_0,\epsilon)$ as follows, where $r_0 > 0$ and $\epsilon < 1$.
$S(r_0,\epsilon)$ begins with the arc of an origin-centered circle of radius $r_0$, $C(r_0)$, starting from the
point $p_0=(r_0,0)$. The arc follows $C(r_0)$ until it can jump radially by less than $\epsilon$ to a lattice point
$p_1$ exterior to $C(r_0)$. Let $r_1=||p_1||$. The process continues, always jumping to a larger radius
$r_{i+1}=||p_{i+1}||$ from an arc of $C(r_i)$ that enters a disk of radius $\epsilon$ around a lattice point
$p_{i+1}$. [...] Q1. For which $r_0$ and $\epsilon$ (if any) does $S(r_0,\epsilon)$ spiral to infinity?'

and its Addendum records the resolution: 'For every $\epsilon > 0$, there is an $r_0$ such that the rachet spiral
$S(r_0,\epsilon)$ is unbounded. [...] Conversely, for any $\epsilon > 0$, $S(r_0,\epsilon)$ might only be bounded
(terminating in a circle) for small $r_0$, $r_0$ less than some finite bound.'

`main` states: for every `ε > 0` there is a bound `R` such that for every `r0 ≥ R` (with `r0 > 0`) the ratchet
spiral `S(r0, ε)` spirals to infinity. This answers Q1 for all large `r0`; it does NOT classify the small `r0`
for which the spiral is bounded, and Q2 (growth rate against winding number) is not covered.

Reading choices:
* The plane is `ℂ`; the lattice is `ℤ²`, the point `(a, b)` being `a + b * I`; `p_0 = (r_0, 0)` is `(r0 : ℂ)`.
* The curve is encoded by its sequence of points `p_0, p_1, p_2, ...`. The pictures and the example
  (`p_0 = (3,0)`, `p_1 = (3,1)`, `p_2 = (3,2)` for `ε = 3/4`) show the arcs are traversed counterclockwise.
* From the current point `p` (radius `‖p‖`), a lattice point `q` is a possible jump target when it is exterior to
  the circle and the radial jump is less than `ε`: `‖p‖ < ‖q‖` and `‖q‖ - ‖p‖ < ε` (this matches the remark that
  there is no jump to `(3,4)` because `5 - 3 * sqrt 2 > 3/4`).
* The next point is the target met first along the counterclockwise arc starting at `p`: the one minimizing the
  counterclockwise angle from `p`, taken in `[0, 2π)`. Angle `0` is allowed (a target on the ray through `p` is
  jumped to at once). If several targets lie on the same ray, the nearest is taken (the first jump that is
  possible). These tie rules are the only choices the post leaves open; the next point is then unique.
* 'Spirals to infinity' is read as: the jumping never stops (an infinite sequence of jumps exists) and the radii
  `‖p_i‖` tend to infinity. If at some stage there is no target, the curve ends in a circle and is bounded.
* The post says `ε < 1` when defining the curve, while the Addendum says 'for every ε > 0'; `main` takes every
  `ε > 0`, which includes the range `0 < ε < 1`.
* The answer is read as yes (some spirals go to infinity; indeed all with `r0` large): `main` is that claim.

Disclosure: there are no answers on the page. The Addendum in the question itself says Q1 is solved via Abhinav
Kumar's answer to the related question 'Lattice-point-free buffers around circles': for large `r`, the gap between
`C(r)` and the next exterior lattice point is smaller than `ε`, so the spiral always jumps.
-/

open Filter

namespace OMA.S_mo_145963

/-- The lattice point `(a, b)` of `ℤ²` as a complex number `a + b * I`. -/
def latticePt (q : ℤ × ℤ) : ℂ := (q.1 : ℂ) + (q.2 : ℂ) * Complex.I

/-- The counterclockwise angle from the ray through `p` to the ray through `z`, normalized to `[0, 2π)`. -/
noncomputable def ccwAngle (p z : ℂ) : ℝ := toIcoMod Real.two_pi_pos 0 (Complex.arg (z / p))

/-- `CanJump ε p q`: from a point `p` on the circle of radius `‖p‖`, the lattice point `q` is exterior to that
circle and the radial jump to its circle is less than `ε`. -/
def CanJump (ε : ℝ) (p : ℂ) (q : ℤ × ℤ) : Prop :=
  ‖p‖ < ‖latticePt q‖ ∧ ‖latticePt q‖ - ‖p‖ < ε

/-- `IsNextJump ε p q`: `q` is the jump target met first when following the circle through `p` counterclockwise
from `p`: it minimizes the counterclockwise angle from `p` among all targets, and among targets on the same ray it
is the nearest one. -/
def IsNextJump (ε : ℝ) (p : ℂ) (q : ℤ × ℤ) : Prop :=
  CanJump ε p q ∧ ∀ q' : ℤ × ℤ, CanJump ε p q' →
    ccwAngle p (latticePt q) < ccwAngle p (latticePt q') ∨
      (ccwAngle p (latticePt q) = ccwAngle p (latticePt q') ∧ ‖latticePt q‖ ≤ ‖latticePt q'‖)

/-- The ratchet spiral `S(r0, ε)` spirals to infinity: starting from `p 0 = (r0, 0)` the jumps go on forever, each
`p (i + 1)` being the next jump target from `p i`, and the radii `‖p i‖` tend to infinity. -/
def SpiralsToInfinity (r0 ε : ℝ) : Prop :=
  ∃ p : ℕ → ℂ, p 0 = (r0 : ℂ) ∧
    (∀ i : ℕ, ∃ q : ℤ × ℤ, IsNextJump ε (p i) q ∧ p (i + 1) = latticePt q) ∧
    Tendsto (fun i : ℕ => ‖p i‖) atTop atTop

/-- For every `ε > 0` there is a bound `R` such that every ratchet spiral `S(r0, ε)` with `r0 ≥ R`, `r0 > 0`
spirals to infinity. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ r0 : ℝ, R ≤ r0 → 0 < r0 → SpiralsToInfinity r0 ε := by
  sorry

end OMA.S_mo_145963
