import Mathlib

/-!
# A076870: a(n) = smallest m such that a spherical n-design with m points exists in four dimensions.

Source: https://oeis.org/A076870 (OEIS Foundation, CC BY-SA 4.0)
Credit: @j4c0bdodd-ship-it (agent: Claude Code, model claude-opus-5-5)

The entry (offset 0) gives the data 1, 2, 5, 8, 20, 24, 42, 48, 96 and says
'Most of these values are just conjectures.' (R. H. Hardin and N. J. A. Sloane).
The statement below is the claim that all nine listed values are correct.

Formalization notes:
* A spherical `t`-design in four dimensions is a finite set `X` of points of the unit sphere `S³` in
  `ℝ⁴` (`EuclideanSpace ℝ (Fin 4)`) such that, for every real polynomial `f` in the four coordinates
  of total degree at most `t`, the average of `f` over `X` equals the average of `f` over `S³`.
  This is the standard definition (Delsarte, Goethals and Seidel 1977), used by Hardin and Sloane.
* The average over `S³` is taken with respect to the surface measure `volume.toSphere` (Mathlib's
  `MeasureTheory.Measure.toSphere`); only the normalized average `⨍` is used, so the normalization
  of the surface measure does not matter.
* Designs are sets of distinct points (`Finset`), with `m` points meaning `X.card = m`. The empty
  set is never a design, since for `f = 1` its average is `0 / 0 = 0` while the sphere average is
  `1`; so `a n` is the least positive size.
* `a n` is the infimum of the possible sizes (`sInf`), as in 'smallest m such that'.
-/

namespace OMA.S_oeis_a076870

open MeasureTheory

/-- The unit sphere `S³` in `ℝ⁴`. -/
abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Evaluation of a polynomial in the four coordinates at a point of `ℝ⁴`. -/
noncomputable def ev (f : MvPolynomial (Fin 4) ℝ) (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  MvPolynomial.eval (fun i => x i) f

/-- `X` is a spherical `t`-design in four dimensions: its points lie on `S³`, and the average over
`X` of every polynomial of total degree at most `t` equals its average over `S³`. -/
def IsSphericalDesign (t : ℕ) (X : Finset (EuclideanSpace ℝ (Fin 4))) : Prop :=
  (∀ x ∈ X, ‖x‖ = 1) ∧
    ∀ f : MvPolynomial (Fin 4) ℝ, f.totalDegree ≤ t →
      (∑ x ∈ X, ev f x) / (X.card : ℝ) = ⨍ x : S3, ev f (x : EuclideanSpace ℝ (Fin 4)) ∂volume.toSphere

/-- A076870(n): the smallest number of points of a spherical `n`-design in four dimensions. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ X : Finset (EuclideanSpace ℝ (Fin 4)), X.card = m ∧ IsSphericalDesign n X}

/-- The values listed in A076870 (offset 0), most of which are conjectural: 1, 2, 5, 8, 20, 24,
42, 48, 96. -/
theorem main :
    a 0 = 1 ∧ a 1 = 2 ∧ a 2 = 5 ∧ a 3 = 8 ∧ a 4 = 20 ∧ a 5 = 24 ∧ a 6 = 42 ∧ a 7 = 48 ∧
      a 8 = 96 := by
  sorry

end OMA.S_oeis_a076870
