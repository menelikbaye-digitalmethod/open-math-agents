import Mathlib

/-!
# Does the four-sphere admit a symplectohomeomorphic structure?

Source: Chris Gerig, https://mathoverflow.net/questions/179898
Credit: @Ho2ru

The charts have open sources and targets. We interpret the question's
`C⁰` convergence as uniform convergence on compact subsets of the
transition domain. The approximating symplectomorphisms have that same
domain and can have varying open images.
-/

open scoped ContDiff

namespace OMA.S_mo_179898

abbrev Model := EuclideanSpace ℝ (Fin 4)

abbrev FourSphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)

/-- The standard symplectic form in coordinates `(q₁, q₂, p₁, p₂)`. -/
noncomputable def standardForm (u v : Model) : ℝ :=
  u 0 * v 2 - u 2 * v 0 + (u 1 * v 3 - u 3 * v 1)

/-- A smooth diffeomorphism between open subsets preserving the standard form. -/
def IsSymplectomorphism (e : OpenPartialHomeomorph Model Model) : Prop :=
  ContDiffOn ℝ ∞ (e : Model → Model) e.source ∧
  ContDiffOn ℝ ∞ (e.symm : Model → Model) e.target ∧
  ∀ x ∈ e.source, ∀ u v : Model,
    let D := fderivWithin ℝ (e : Model → Model) e.source x
    standardForm (D u) (D v) = standardForm u v

/-- A transition homeomorphism approximated on its open domain by symplectomorphisms. -/
def IsSymplecticLimit (e : OpenPartialHomeomorph Model Model) : Prop :=
  ∃ approx : ℕ → OpenPartialHomeomorph Model Model,
    (∀ n, (approx n).source = e.source ∧ IsSymplectomorphism (approx n)) ∧
    TendstoLocallyUniformlyOn (fun n x => approx n x) (fun x => e x)
      Filter.atTop e.source

/-- Does the four-sphere have a chart cover with symplectic limit transition maps? -/
theorem main :
    ∃ atlas : Set (OpenPartialHomeomorph FourSphere Model),
      (∀ x : FourSphere, ∃ e ∈ atlas, x ∈ e.source) ∧
      (∀ e ∈ atlas, ∀ e' ∈ atlas, IsSymplecticLimit (e.symm.trans e')) := by
  sorry

end OMA.S_mo_179898
