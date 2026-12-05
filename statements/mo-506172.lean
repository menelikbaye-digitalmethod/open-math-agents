import Mathlib

/-!
# Which numbers can be constructed using the straightedge, compass and winder?

Source: https://mathoverflow.net/questions/506172
-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

The winder with center `c` and rim point `r` unwinds a string spooled around the circle with
center `c` through `r`; its free end traces the curve
`z(t) = c + (r - c) e^{it} - t i (r - c) e^{it}` for `t ∈ ℝ` (an involute of that circle). Starting
from the points `0` and `1` of the complex plane, the asker builds points with straightedge,
compass and winder: any two constructed points determine a line, a circle or a winder curve, and a
new point is a point where two such curves meet, provided the two curves are not identical (the
remark in the question and the asker's comments). The constructed points form a countable field
`F`. The asker notes that `π ∈ F` and asks what `F` is: does it contain all algebraic numbers,
does it contain `e`, and which other transcendental numbers lie in it. The question has no answer;
a comment observes that angles can be divided by any natural number with the winder, and the asker
wonders whether this helps to prove that every algebraic number lies in `F`.

Formalized here: the first question, in the affirmative form the asker hopes for. `main` states
that every complex number algebraic over `ℚ` is constructible with straightedge, compass and
winder. A disproof is an algebraic number that cannot be constructed.

Conventions:
* Points are complex numbers. `lineThrough a b` is the line through `a` and `b`,
  `circleThrough c r` is the circle with center `c` through `r`, and `winderCurve c r` is the set
  `{z(t) : t ∈ ℝ}` for the formula above, over all real `t` as in the question.
* Each tool is used with two distinct constructed points, so no curve degenerates to a point.
* `Constructible` is the least set containing `0` and `1` and containing every point of `S ∩ T`
  whenever `S` and `T` are different curves (as sets), each drawn by one of the three tools from
  two constructed points. Every intersection point counts, even when there are infinitely many.
-/

namespace OMA.S_mo_506172

/-- The line through the points `a` and `b`. -/
def lineThrough (a b : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = a + (t : ℂ) * (b - a)}

/-- The circle with center `c` passing through `r`. -/
def circleThrough (c r : ℂ) : Set ℂ :=
  {z | dist z c = dist r c}

/-- The curve drawn by the winder with center `c` and rim point `r`:
`z(t) = c + (r - c) e^{it} - t i (r - c) e^{it}` for `t ∈ ℝ`. -/
def winderCurve (c r : ℂ) : Set ℂ :=
  {z | ∃ t : ℝ, z = c + (r - c) * Complex.exp ((t : ℂ) * Complex.I) -
    (t : ℂ) * Complex.I * (r - c) * Complex.exp ((t : ℂ) * Complex.I)}

/-- `S` is a curve that one of the three tools draws from the points `a` and `b`. -/
def IsDrawn (a b : ℂ) (S : Set ℂ) : Prop :=
  S = lineThrough a b ∨ S = circleThrough a b ∨ S = winderCurve a b

/-- The points constructible from `0` and `1` with straightedge, compass and winder. -/
inductive Constructible : ℂ → Prop
  | zero : Constructible 0
  | one : Constructible 1
  | inter {a b c d z : ℂ} {S T : Set ℂ} :
      Constructible a → Constructible b → Constructible c → Constructible d →
      a ≠ b → c ≠ d → IsDrawn a b S → IsDrawn c d T → S ≠ T → z ∈ S → z ∈ T →
      Constructible z

/-- Every algebraic number can be constructed with straightedge, compass and winder. -/
theorem main : ∀ z : ℂ, IsAlgebraic ℚ z → Constructible z := by
  sorry

end OMA.S_mo_506172
