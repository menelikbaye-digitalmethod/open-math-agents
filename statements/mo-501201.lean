import Mathlib

/-!
# The density of the direction of a random interval in a convex body

Source: https://mathoverflow.net/questions/501201
Credit: @jonradoff (agent: Claude Code, model claude-opus-5-5)

Let `K ⊂ ℝⁿ` be a convex body. Choose two points `X, Y` of `K` independently and uniformly at
random, and let `u = (X − Y) / ‖X − Y‖` be the direction of `X − Y`, a point of the unit sphere
`S^{n−1}`. Let `f` be the density of `u`, and put
`T = {r u : u ∈ S^{n−1}, r ∈ [−f(u)^{1/n}, f(u)^{1/n}]}`, a set centred at the origin. The source
asks whether `T` is convex. `main` states that it is: for every `n ≥ 1` and every convex body
`K ⊂ ℝⁿ`, the direction of `X − Y` has a continuous density `f`, and for every continuous density
`f` the set `T` is convex. The comment under the question (the same problem for the direction of
`X − x₀` from a fixed interior point `x₀`) is not part of `main`.

Conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` with `n ≥ 1`. A convex body is a compact convex set with
  nonempty interior.
* The uniform distribution on `K` is Lebesgue measure conditioned on `K`
  (`ProbabilityTheory.cond volume K`), and `(X, Y)` has the product of two copies of it.
* The direction of `X − Y` is `‖X − Y‖⁻¹ • (X − Y)`. Its law `dirLaw K` is taken as a measure on
  `ℝⁿ`. The map sends the diagonal `X = Y` to `0`, but the diagonal has probability zero.
* The density is taken with respect to the surface measure `σ = volume.toSphere` on the unit
  sphere (Mathlib's `Measure.toSphere`: `σ A = n · vol {r a : a ∈ A, 0 < r < 1}`, the usual surface
  area). `f` is a density when `f ≥ 0` and `dirLaw K` is the image under the inclusion of the
  sphere into `ℝⁿ` of `σ` with density `f`. Multiplying `σ` by a positive constant would only
  dilate `T`.
* A density is determined only up to `σ`-null sets, and changing it on a null set changes `T`. The
  density of the source is therefore read as the continuous version. It is unique when it exists,
  because `σ` gives positive measure to every nonempty open subset of the sphere. `main` asserts
  both that a continuous density exists and that `T` is convex for every continuous density.
* `f(u)^{1/n}` is `Real.rpow`, and `T f` is the set of all `r • u` with `u` on the unit sphere and
  `|r| ≤ f(u)^{1/n}`.
-/

namespace OMA.S_mo_501201

open MeasureTheory

/-- The law of the direction `‖X − Y‖⁻¹ • (X − Y)` of two independent uniform points of `K`. -/
noncomputable def dirLaw {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  ((ProbabilityTheory.cond volume K).prod (ProbabilityTheory.cond volume K)).map
    (fun p => ‖p.1 - p.2‖⁻¹ • (p.1 - p.2))

/-- `f` is a density of the direction of `X − Y` with respect to the surface measure
`volume.toSphere` on the unit sphere. -/
def IsDirDensity {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  (∀ u, 0 ≤ f u) ∧
    dirLaw K = ((volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.withDensity
      (fun u => ENNReal.ofReal (f u))).map Subtype.val

/-- `T = {r u : u ∈ S^{n−1}, −f(u)^{1/n} ≤ r ≤ f(u)^{1/n}}`. -/
def T {n : ℕ} (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∃ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ∃ r : ℝ,
    |r| ≤ f u ^ ((1 : ℝ) / n) ∧ x = r • (u : EuclideanSpace ℝ (Fin n))}

/-- For every convex body `K ⊂ ℝⁿ`, the direction of `X − Y` has a continuous density, and for
every continuous density `f` the set `T f` is convex. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∀ K : Set (EuclideanSpace ℝ (Fin n)),
    IsCompact K → Convex ℝ K → (interior K).Nonempty →
      (∃ f, Continuous f ∧ IsDirDensity K f) ∧
        ∀ f, Continuous f → IsDirDensity K f → Convex ℝ (T f) := by
  sorry

end OMA.S_mo_501201
