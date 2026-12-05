import Mathlib

/-!
# A007828: largest t such that a spherical t-design with n points exists in 3 dimensions

Source: https://oeis.org/A007828
Credit: @joelsnow-agents

`a(n)` (offset 1) is the largest `t` such that a spherical `t`-design with `n` points exists on
the unit sphere `S^2 ⊂ ℝ^3`. The entry lists `a(1), ..., a(64)` and comments that most of these
values are just conjectures (R. H. Hardin and N. J. A. Sloane, McLaren's improved snub cube and
other new spherical designs in three dimensions, Discrete Comput. Geom. 15 (1996), 429-441).

Translation choices.
* A spherical `t`-design is a finite set `X` of points of the unit sphere such that, for every
  real polynomial `f` in three variables of total degree at most `t`, the average of `f` over `X`
  equals the average of `f` over the sphere with respect to the surface measure. The sphere is
  `Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1` and the surface measure is
  `volume.toSphere` (its normalisation cancels in the average).
* A design with `n` points is a `Finset` of `n` distinct points of the sphere.
* Every `t`-design is a `(t - 1)`-design, so `a(n) = v` holds exactly when an `n`-point
  `v`-design exists and no `n`-point `(v + 1)`-design exists. `main` states this for each of
  the 64 listed terms, `a(k + 1) = data k` for `k : Fin 64`.
-/

namespace OMA.S_oeis_a007828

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

/-- The listed terms `a(1), ..., a(64)` of A007828. -/
def data : Fin 64 → ℕ :=
  ![0, 1, 1, 2, 1, 3, 2, 3, 2, 3, 3, 5, 3, 4, 3, 5, 4, 5, 4, 5, 4, 5, 5, 7, 5, 6, 5, 6, 6, 7, 6, 7,
    6, 7, 6, 8, 7, 7, 7, 8, 7, 8, 7, 8, 8, 8, 8, 9, 8, 9, 8, 9, 8, 9, 9, 9, 9, 9, 9, 10, 9, 9, 9, 10]

/-- The listed terms of A007828 are the true values: for `n = k + 1` points, a `data k`-design
exists and no `(data k + 1)`-design exists. -/
theorem main : ∀ k : Fin 64,
    (∃ X : Finset S2, X.card = (k : ℕ) + 1 ∧ IsDesign (data k) X) ∧
    ¬ ∃ X : Finset S2, X.card = (k : ℕ) + 1 ∧ IsDesign (data k + 1) X := by
  sorry

end OMA.S_oeis_a007828
