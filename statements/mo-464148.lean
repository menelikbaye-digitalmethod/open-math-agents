import Mathlib

/-!
# Does there exist a plane curve such that it has the heart curve as catacaustic?

Source: https://mathoverflow.net/questions/464148
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

A light source sits at a point `L` of the plane and a curve `C` reflects the light rays coming
from `L`. The catacaustic of `C` with respect to `L` is the envelope of the reflected rays. The
source recalls that the cardioid and the nephroid are catacaustics of the circle and that the
nephroid is a catacaustic of the cardioid, and asks: is there a plane curve `C` that has the heart
curve `(x² + y² − 1)³ = x² y³` as its catacaustic, for some suitably chosen light source? `main`
states the affirmative answer: some plane curve and some point `L` have exactly the heart curve as
catacaustic. The second ask of the source (a computational approach for finding such a curve) is
not stated.

Conventions.
* The plane is `EuclideanSpace ℝ (Fin 2)`, with coordinates `x = p 0` and `y = p 1`. The heart
  curve is the whole zero set of `(x² + y² − 1)³ − x² y³`.
* A plane curve is a map `m : ℝ → plane` on a parameter interval `[a, b]` with `a < b`. It is
  smooth (`C^∞`) on `[a, b]` and has only finitely many singular parameters (where `m'(t) = 0`) in
  `(a, b)`. Singular points such as cusps are allowed, as on the source's cardioid
  mirror. The curve need not be simple or closed. Without a bound on the number of singular
  parameters, infinitely many short arcs of ellipses with a focus at `L` (each sends its reflected
  rays through one point) could make the closure below any compact set.
* Reflection. At a parameter `t ∈ (a, b)` with `m'(t) ≠ 0` and `m(t) ≠ L`, the light arrives along
  the unit vector `u` from `L` to `m(t)` and leaves `m(t)` along `r(t)`, the mirror image of `u` in
  the tangent line: `r(t) = (2 ⟪u, w⟫ / ‖w‖²) • w − u` with `w = m'(t)`. No ray is reflected at a
  singular parameter or where the curve passes through `L`. As in the classical definition, the
  curve reflects on both sides and rays are not blocked by other parts of the curve.
* Envelope. For the family of reflected lines `s ↦ {m(s) + α • r(s)}`, the point `m(t) + α • r(t)`
  is a characteristic point at `t` when `m'(t) + α • r'(t)` is parallel to `r(t)`. Writing the
  lines as the zero sets of `F(p, s) = r(s) × (p − m(s))`, this is the classical envelope condition
  `F = ∂F/∂s = 0`. It depends neither on the parametrization nor on the length of `r`.
* The catacaustic is the closure of the set of characteristic points at the regular parameters.
  The closure adds the points that the envelope only approaches, at singular parameters or where
  the curve passes through `L`. Without it the source's first example would fail: the catacaustic
  of a circle for a light source on the circle is a cardioid whose cusp is the light source
  itself, where no ray is reflected.
* Rays or lines. The source speaks of light rays, which leave the curve: the points with
  `α ≥ 0`. The classical catacaustic uses the whole reflected lines and so also contains virtual
  points behind the mirror. `main` asks for both: the catacaustic made from the rays is the heart
  curve, and so is the one made from the lines. This is stronger than either reading alone.
* The light source is a point of the plane, as in the source's definition. Parallel light (a
  source at infinity, as in the source's example of the nephroid as a catacaustic of the circle)
  is not allowed, which only strengthens the existence claim.
-/

namespace OMA.S_mo_464148

open scoped RealInnerProductSpace ContDiff

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The heart curve `(x² + y² − 1)³ = x² y³`. -/
def heartCurve : Set Plane := {p | (p 0 ^ 2 + p 1 ^ 2 - 1) ^ 3 = p 0 ^ 2 * p 1 ^ 3}

/-- `m` on `[a, b]` is a plane curve: smooth on `[a, b]`, with finitely many singular parameters
in `(a, b)`. -/
def IsPlaneCurve (m : ℝ → Plane) (a b : ℝ) : Prop :=
  a < b ∧ ContDiffOn ℝ ∞ m (Set.Icc a b) ∧ {t ∈ Set.Ioo a b | deriv m t = 0}.Finite

/-- The direction of the ray reflected at `m t`: the unit vector `u` from `L` to `m t`, reflected
in the tangent line of the curve at `t`. -/
noncomputable def reflDir (m : ℝ → Plane) (L : Plane) (t : ℝ) : Plane :=
  (2 * ⟪‖m t - L‖⁻¹ • (m t - L), deriv m t⟫ / ‖deriv m t‖ ^ 2) • deriv m t -
    ‖m t - L‖⁻¹ • (m t - L)

/-- `p = m t + α • r t` is a characteristic point of the family of reflected lines at `t`:
`m'(t) + α • r'(t)` is parallel to `r(t)`. -/
def IsCharPoint (m : ℝ → Plane) (L : Plane) (t α : ℝ) (p : Plane) : Prop :=
  p = m t + α • reflDir m L t ∧
    ∃ r' : Plane, HasDerivAt (reflDir m L) r' t ∧
      ∃ β : ℝ, deriv m t + α • r' = β • reflDir m L t

/-- The catacaustic of the curve `m` on `[a, b]` for the light source `L`: the closure of the
characteristic points `m t + α • r t` with `α ∈ A`, over the parameters `t ∈ (a, b)` with
`m'(t) ≠ 0` and `m t ≠ L`. Take `A = Set.Ici 0` for the reflected rays and `A = Set.univ` for the
whole reflected lines. -/
def catacaustic (m : ℝ → Plane) (L : Plane) (a b : ℝ) (A : Set ℝ) : Set Plane :=
  closure {p | ∃ t ∈ Set.Ioo a b, deriv m t ≠ 0 ∧ m t ≠ L ∧ ∃ α ∈ A, IsCharPoint m L t α p}

/-- Some plane curve has the heart curve as catacaustic for some light source `L`, both for the
reflected rays and for the whole reflected lines. -/
theorem main : ∃ (m : ℝ → Plane) (a b : ℝ) (L : Plane), IsPlaneCurve m a b ∧
    catacaustic m L a b (Set.Ici 0) = heartCurve ∧ catacaustic m L a b Set.univ = heartCurve := by
  sorry

end OMA.S_mo_464148
