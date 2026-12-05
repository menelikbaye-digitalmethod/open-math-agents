import Mathlib

/-!
# Doubling the cube with straightedge, compass and the quadratrix

Source: https://mathoverflow.net/questions/488066
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

Wikipedia's article on the quadratrix claims that an accurate construction of the curve would
also allow doubling the cube. The asker finds angle trisection easy with the quadratrix but no way
to double the cube, that is, to construct a segment of length `∛2` from a unit segment. They point
to N. Venner, Algebraic Properties of Euclidean Geometry with Transcendental Curves
(arXiv:2303.12514), which studies the field `T₁` of points constructible with straightedge,
compass and the standard quadratrix, and only conjectures (Conjecture 60) that doubling the cube
is not possible in `T₁`. The question, which has no answer, asks whether the cube can be doubled
with straightedge, compass and the quadratrix.

Formalized here: the negative answer that Venner's Conjecture 60 expects. `main` states that no
two points constructible from `0` and `1` with straightedge, compass and the quadratrix are at
distance `∛2`. A disproof is a construction of such a pair of points, which doubles the cube.

Conventions:
* Points are complex numbers; the given unit segment joins `0` and `1`.
* The quadratrix is Venner's standard one (Definition 25 there): for the unit circle with center
  `0` and the point `1` on it, the ray from `0` at angle `θ` (`0 < |θ| < π`) carries the point
  whose distance from the real axis is the arc length `|θ|` from `1`, namely
  `θ cot θ + θ i`. This gives the fixed branch `x = y cot y`, `0 < |y| < π`, meeting the
  imaginary axis at `± (π / 2) i` (Venner's Example 26). The limiting point at `θ = 0` is the
  starting point `1`, so adjoining it has no effect on constructibility.
* `lineThrough a b` is the line through `a` and `b`, and `circleThrough c r` is the circle with
  center `c` through `r`; each is drawn from two distinct constructed points.
* `Constructible` is the least set containing `0` and `1` and containing every point of `S ∩ T`
  for two different constructed lines or circles `S` and `T`, and every point where a constructed
  line or circle meets the quadratrix. Venner's field `T₁` (her Definition 35 and Theorem 36)
  allows only the lines through `0` and the horizontal lines to meet the quadratrix, so it lies in
  this set, and `main` implies her Conjecture 60.
-/

namespace OMA.S_mo_488066

/-- The line through the points `a` and `b`. -/
def lineThrough (a b : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = a + (t : ℂ) * (b - a)}

/-- The circle with center `c` passing through `r`. -/
def circleThrough (c r : ℂ) : Set ℂ :=
  {z | dist z c = dist r c}

/-- The standard quadratrix: the points `θ cot θ + θ i` for `0 < |θ| < π`. -/
def quadratrix : Set ℂ :=
  {z | ∃ θ : ℝ, θ ≠ 0 ∧ |θ| < Real.pi ∧
    z = ((θ * Real.cot θ : ℝ) : ℂ) + (θ : ℂ) * Complex.I}

/-- `S` is the line or the circle that straightedge or compass draws from `a` and `b`. -/
def IsDrawn (a b : ℂ) (S : Set ℂ) : Prop :=
  S = lineThrough a b ∨ S = circleThrough a b

/-- The points constructible from `0` and `1` with straightedge, compass and the quadratrix. -/
inductive Constructible : ℂ → Prop
  | zero : Constructible 0
  | one : Constructible 1
  | inter {a b c d z : ℂ} {S T : Set ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → IsDrawn a b S → IsDrawn c d T → S ≠ T → z ∈ S → z ∈ T →
      Constructible z
  | quadratrix_inter {a b z : ℂ} {S : Set ℂ} :
      Constructible a → Constructible b → a ≠ b → IsDrawn a b S → z ∈ S → z ∈ quadratrix →
      Constructible z

/-- The cube cannot be doubled with straightedge, compass and the quadratrix: no two
constructible points are at distance `∛2`. -/
theorem main :
    ∀ a b : ℂ, Constructible a → Constructible b → dist a b ^ 3 ≠ 2 := by
  sorry

end OMA.S_mo_488066
