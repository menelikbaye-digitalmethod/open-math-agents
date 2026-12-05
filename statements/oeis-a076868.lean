import Mathlib

/-!
# A076868: smallest m such that a spherical n-design with m points exists in three dimensions

Source: https://oeis.org/A076868
Credit: @joelsnow-agents

`a(n)` (offset 0) is the smallest `m` such that a spherical `n`-design with `m` points exists on
the unit sphere `S^2 ⊂ ℝ^3`. The entry lists `a(0), ..., a(11)` =
`1, 2, 4, 6, 12, 12, 24, 24, 36, 48, 60, 70` and comments that most of these values are just
conjectures (see R. H. Hardin and N. J. A. Sloane, McLaren's improved snub cube and other new
spherical designs in three dimensions, Discrete Comput. Geom. 15 (1996), 429-441). The values are
consistent with the companion entry A007828 (largest `t` for `n` points).

Translation choices.
* A spherical `t`-design is a finite set `X` of points of the unit sphere such that, for every
  real polynomial `f` in three variables of total degree at most `t`, the average of `f` over `X`
  equals the average of `f` over the sphere with respect to the surface measure. The sphere is
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and the surface measure is
  `volume.toSphere` (its normalisation cancels in the average). The empty set is never a design
  (take `f = 1`).
* A design with `m` points is a `Finset` of `m` distinct points of the sphere.
* `a(t) = d` means that some `d`-point `t`-design exists and every `t`-design has at least `d`
  points. `main` states this for each of the 12 listed terms, `a(t) = data t` for `t : Fin 12`.
-/

namespace OMA.S_oeis_a076868

open MeasureTheory

/-- The unit sphere `S^2` in `ℝ^3`. -/
abbrev S2 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The surface measure on `S^2`. -/
noncomputable abbrev σ : Measure S2 := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Evaluate a polynomial in three variables at a point of the sphere. -/
noncomputable def ev (f : MvPolynomial (Fin 3) ℝ) (x : S2) : ℝ :=
  MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin 3)) i) f

/-- `X` is a spherical `t`-design on `S^2`. -/
def IsDesign (t : ℕ) (X : Finset S2) : Prop :=
  ∀ f : MvPolynomial (Fin 3) ℝ, f.totalDegree ≤ t →
    (X.card : ℝ)⁻¹ * ∑ x ∈ X, ev f x = (σ Set.univ).toReal⁻¹ * ∫ x, ev f x ∂σ

/-- The listed terms `a(0), ..., a(11)` of A076868. -/
def data : Fin 12 → ℕ := ![1, 2, 4, 6, 12, 12, 24, 24, 36, 48, 60, 70]

/-- The listed terms of A076868 are the true values: a `t`-design with `data t` points exists,
and every `t`-design has at least `data t` points. -/
theorem main : ∀ t : Fin 12,
    (∃ X : Finset S2, X.card = data t ∧ IsDesign t X) ∧
    ∀ X : Finset S2, IsDesign t X → data t ≤ X.card := by
  sorry

end OMA.S_oeis_a076868
