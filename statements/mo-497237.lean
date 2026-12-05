import Mathlib

/-!
# Perturbation of the volume of John ellipsoids

Source: https://mathoverflow.net/questions/497237
Credit: @lucataco

The question (asked by urashima). Let `Ω ⊂ ℝ^n_x × ℝ_t` be a convex domain. For each `t ∈ ℝ`,
define the slice `Ω_t := {x ∈ ℝ^n | (x, t) ∈ Ω}`, and let `J_t` denote the John ellipsoid of `Ω_t`,
i.e., the ellipsoid of maximal volume contained in `Ω_t`. Two things are asked:
(1) Is the function `t ↦ -log(vol(J_t))` convex?
(2) Is the union `⋃_t {(x, t) | x ∈ J_t} ⊂ ℝ^n × ℝ` a convex subset?

Status on the page. (1) is answered Yes by Ilya Bogdanov (answer 497432, the only answer, not
accepted): he writes out the midpoint inequality `vol(J_{-1}) vol(J_1) ≤ vol(J_0)^2`, after reducing
to concentric ellipsoids with common principal axes, and says that the general case is proved in
the same way. (2) is answered No in a comment by Ivan Izmestiev (a tetrahedron in `ℝ^2 × ℝ`).
Nothing here is new; the proof file formalises the argument of the answer for arbitrary weights.

What `main` states: question (1), with answer Yes. For every `n`, every convex set
`Ω ⊆ ℝ^n × ℝ`, every convex set `I ⊆ ℝ` (an interval) and every family `J` such that, for each
`t ∈ I`, the set `J t` is an ellipsoid of maximal volume contained in the slice `Ω_t`, the function
`t ↦ -log(vol(J t))` is convex on `I` (Mathlib's `ConvexOn`).

Encoding.
* `ℝ^n` is `EuclideanSpace ℝ (Fin n)`, `vol` is its Lebesgue measure `MeasureTheory.volume`, turned
  into a real number by `ENNReal.toReal`, and `log` is `Real.log`. The volume of an ellipsoid is
  positive and finite, so no junk value of `toReal` or `Real.log` is involved.
* `slice Ω t` is the slice `Ω_t`.
* `IsEllipsoid E`: `E` is the image of the open unit ball under an invertible affine map
  `x ↦ c + A x` (`A` a linear automorphism of `ℝ^n`). The ball is taken open because the question
  is about a domain, that is, an open set: the slices are then open, and a bounded open convex set
  contains no closed ellipsoid of maximal volume (a compact ellipsoid inside it can always be
  enlarged), whereas it does contain an open one. For closed convex bodies the open ellipsoid of
  maximal volume is the interior of the usual closed John ellipsoid and has the same volume.
* `IsJohnEllipsoid K E`: `E` is an ellipsoid, `E ⊆ K`, and every ellipsoid contained in `K` has
  volume at most that of `E`. Uniqueness of the John ellipsoid is not needed and not asserted: all
  ellipsoids of maximal volume in `K` have the same volume, so the function of the question does
  not depend on the choice.
* Where the function is defined. The John ellipsoid of `Ω_t` exists only for some `t` (for a
  bounded convex domain: exactly for the `t` in the open interval of those `t` with `Ω_t`
  nonempty). The question takes its existence for granted; `main` does the same by quantifying
  over all intervals `I` on which a John ellipsoid `J t` of `Ω_t` is given, and asserts convexity
  of `t ↦ -log(vol(J t))` on every such `I`. Existence of John ellipsoids is not stated or proved
  here. Outside such intervals the function of the question is undefined (or `+∞` by convention)
  and nothing is claimed.
* `Ω` is only assumed convex. The question says convex domain (open, connected); openness is not
  needed for the conclusion, so `main` is stated for every convex set and covers convex domains in
  particular. No boundedness assumption is made.

Not stated here: question (2), the convexity of the union of the John ellipsoids (false, by the
comment mentioned above).
-/

namespace OMA.S_mo_497237

open MeasureTheory

/-- The slice `Ω_t = {x | (x, t) ∈ Ω}` of a subset `Ω` of `ℝ^n × ℝ`. -/
def slice {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (x, t) ∈ Ω}

/-- An ellipsoid in `ℝ^n`: the image of the open unit ball under an invertible affine map. -/
def IsEllipsoid {n : ℕ} (E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ (c : EuclideanSpace ℝ (Fin n))
    (A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)),
    E = (fun x => c + A x) '' Metric.ball 0 1

/-- `E` is a John ellipsoid of `K`: an ellipsoid of maximal volume contained in `K`. -/
def IsJohnEllipsoid {n : ℕ} (K E : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsEllipsoid E ∧ E ⊆ K ∧
    ∀ E' : Set (EuclideanSpace ℝ (Fin n)), IsEllipsoid E' → E' ⊆ K → volume E' ≤ volume E

theorem main : ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)), Convex ℝ Ω →
    ∀ (I : Set ℝ) (J : ℝ → Set (EuclideanSpace ℝ (Fin n))), Convex ℝ I →
      (∀ t ∈ I, IsJohnEllipsoid (slice Ω t) (J t)) →
        ConvexOn ℝ I (fun t => -Real.log (volume (J t)).toReal) := by
  sorry

end OMA.S_mo_497237
