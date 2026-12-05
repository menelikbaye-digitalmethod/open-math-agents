import Mathlib

/-!
# Functions approximated by rolling epicycle curves

Source: https://mathoverflow.net/questions/75205
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Take radii `r₁ > r₂ > ⋯ > rₙ > 0` and nested circles `C₁ ⊃ C₂ ⊃ ⋯ ⊃ Cₙ` with these radii, all
resting at first on the `x`-axis, tangent to it at `(0,0)`. `C₁` rolls on the `x`-axis (which plays
the part of `C₀`), and each `Cᵢ` with `i ≥ 2` rolls on the inside of `Cᵢ₋₁`. Each circle has a
rolling speed `sᵢ`: the arc length that `Cᵢ` rolls on the inside of `Cᵢ₋₁` per unit time, positive
when `Cᵢ` spins clockwise and negative when it spins counterclockwise. The track of the point of the
innermost circle `Cₙ` that touches `(0,0)` at the start is a rolling curve. A function `f` with
`f 0 = 0` is approximated on `[0, X]` when, for every `ε > 0`, some rolling curve stays within an
`ε`-tube around `f`. The source asks two questions. Q1: which functions on an interval `[0, X]` can
be approximated by rolling curves? Q2, a more specific version: can a straight line through `(0,0)`
be approximated on a given interval `[0, X]`?

`main` answers Q2 for every line `y = m x` through `(0,0)` and every `X > 0`: the line can be
approximated on `[0, X]` exactly when `m ≥ 0`. Q1 (the class of all functions that can be
approximated) is not stated. Vertical lines are not functions on `[0, X]`.

Conventions.
* The plane is `ℂ`, with `x` the real part and `y` the imaginary part.
* `c i t` is the centre of `Cᵢ` at time `t`, and `A i t` is the angle by which `Cᵢ` has turned
  counterclockwise since time `0`. The point of `Cᵢ` that lies at angle `β` counterclockwise from
  its lowest point at time `0` (at arc length `rᵢ β` from it along the rim) is then
  `rimPoint (c i t) (r i) (A i t) β`.
* Rolling without slipping at speed `sᵢ` for a time `t` covers the arc length `sᵢ t` on both rims.
  So at time `t` the contact point is the point at arc length `sᵢ t` (counterclockwise) from the
  initial contact point, on the rim of `Cᵢ` and on the rim of `Cᵢ₋₁` alike. For `C₁` this point is
  `(s₁ t, 0)` on the `x`-axis, and `C₁` stands on the axis with its centre at `(s₁ t, r₁)`. For
  `i ≥ 2`, `Cᵢ` lies inside `Cᵢ₋₁` and touches it there, so the centres are `rᵢ₋₁ − rᵢ` apart.
  When `sᵢ > 0` the contact point moves counterclockwise around both rims: `C₁` rolls to the right
  turning clockwise, and `Cᵢ` turns clockwise relative to `Cᵢ₋₁`, as in the source. These
  conditions (`IsRolling`, with the starting position) fix where every circle is at every time,
  the turning angles up to multiples of `2π`, so the rolling curve depends only on the radii and
  the speeds. The number of circles `n ≥ 1` and the real speeds are free.
* A rolling curve is followed from time `0` up to a time `T ≥ 0` that may be chosen. The `ε`-tube
  around `f` on `[0, X]` is the set of points `(x, y)` with `0 ≤ x ≤ X` and `|y − f x| < ε`. The
  curve has to stay in this tube up to time `T` and reach its right end `x = X` at time `T`. As the
  curve starts at `(0,0)` and is continuous, it then also passes within `ε` of every point of the
  graph of `f` over `[0, X]`. So this reading asks at least as much as asking the curve and the graph
  to be within Hausdorff distance `ε`.
-/

namespace OMA.S_mo_75205

/-- The point of a circle with centre `c` and radius `ρ`, turned counterclockwise by the angle `A`
since time `0`, that lies at angle `β` counterclockwise from the circle's lowest point at time `0`. -/
noncomputable def rimPoint (c : ℂ) (ρ A β : ℝ) : ℂ :=
  c - Complex.I * (ρ : ℂ) * Complex.exp (((A + β : ℝ) : ℂ) * Complex.I)

/-- The circles `C₁, …, Cₙ` with radii `r i` and rolling speeds `s i` move with centres `c i t` and
counterclockwise turning angles `A i t`: they start resting on the `x`-axis, tangent to it at
`(0,0)`; `C₁` rolls on the `x`-axis; each `Cᵢ₊₁` rolls on the inside of `Cᵢ`. -/
def IsRolling (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ n → c i 0 = (r i : ℂ) * Complex.I ∧ A i 0 = 0) ∧
  (∀ t : ℝ, c 1 t = ((s 1 * t : ℝ) : ℂ) + (r 1 : ℂ) * Complex.I ∧
    rimPoint (c 1 t) (r 1) (A 1 t) (s 1 * t / r 1) = ((s 1 * t : ℝ) : ℂ)) ∧
  (∀ i, 1 ≤ i → i < n → ∀ t : ℝ,
    rimPoint (c (i + 1) t) (r (i + 1)) (A (i + 1) t) (s (i + 1) * t / r (i + 1)) =
        rimPoint (c i t) (r i) (A i t) (s (i + 1) * t / r i) ∧
      ‖c (i + 1) t - c i t‖ = r i - r (i + 1))

/-- The rolling curve: where the point of the innermost circle `Cₙ` that touched `(0,0)` at time
`0` is at time `t`. -/
noncomputable def track (n : ℕ) (r : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (t : ℝ) : ℂ :=
  rimPoint (c n t) (r n) (A n t) 0

/-- `f` is approximated on `[0, X]` by rolling curves: for every `ε > 0` some rolling curve,
followed from time `0` to a time `T`, stays in the `ε`-tube around `f` over `[0, X]` and reaches
its right end `x = X` at time `T`. -/
def ApproximableOn (f : ℝ → ℝ) (X : ℝ) : Prop :=
  ∀ ε > 0, ∃ (n : ℕ) (r s : ℕ → ℝ) (c : ℕ → ℝ → ℂ) (A : ℕ → ℝ → ℝ) (T : ℝ),
    1 ≤ n ∧ (∀ i, 1 ≤ i → i < n → r (i + 1) < r i) ∧ 0 < r n ∧
    IsRolling n r s c A ∧ 0 ≤ T ∧
    (∀ t ∈ Set.Icc 0 T, 0 ≤ (track n r c A t).re ∧ (track n r c A t).re ≤ X ∧
      |(track n r c A t).im - f (track n r c A t).re| < ε) ∧
    (track n r c A T).re = X

/-- Q2: the line `y = m x` through `(0,0)` can be approximated by rolling curves on `[0, X]`
exactly when `m ≥ 0`. -/
theorem main : ∀ m X : ℝ, 0 < X → (ApproximableOn (fun x => m * x) X ↔ 0 ≤ m) := by
  sorry

end OMA.S_mo_75205
