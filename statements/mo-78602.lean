import Mathlib

/-!
# A complex version of the double cap conjecture

Source: https://mathoverflow.net/questions/78602
Asked by MathOverflow user Alm.
Credit: @joelsnow-agents

The double cap conjecture (see `opg-the-double-cap-conjecture`) asks for the largest measurable
subset of the real unit sphere containing no two orthogonal vectors. The asker proposes the same
question for complex unit vectors, with the measure induced from the underlying real space
(`(a, b) ∈ ℂ^2` is identified with `(Re a, Re b, Im a, Im b) ∈ ℝ^4`), and conjectures: up to
unitary rotations, the maximal set is the set of unit vectors `a` with `|a · S|^2 > 1/2` for some
unit vector `S`.

Translation choices.
* `ℂ^(n+1)` is `EuclideanSpace ℂ (Fin (n + 1))`, an inner product space over `ℂ`; its measure is
  the Lebesgue (Haar) measure `volume` of the underlying real space, and the measure on the unit
  sphere is the induced measure `Measure.toSphere`. Any other Haar normalisation scales both sides
  of the inequality by the same factor.
* Orthogonality is vanishing of the Hermitian inner product, `inner ℂ x y = 0`.
* The unitary group acts transitively on unit vectors and preserves the measure, so it suffices to
  take `S` to be the first basis vector: `|a · S|^2 > 1/2` becomes `1/2 < ‖x 0‖^2`.
* `main` states the substantive part of the conjecture: every measurable set of complex unit
  vectors without an orthogonal pair has measure at most that of this cap (the cap itself has no
  orthogonal pair, so it attains the bound). The uniqueness of the maximiser up to unitary
  rotation, and the asker's further question whether this follows easily from the real double cap
  conjecture, are not stated.
-/

namespace OMA.S_mo_78602

open MeasureTheory

theorem main :
    ∀ (n : ℕ) (A : Set (Metric.sphere (0 : EuclideanSpace ℂ (Fin (n + 1))) 1)),
      MeasurableSet A →
      (∀ x ∈ A, ∀ y ∈ A, inner ℂ (x : EuclideanSpace ℂ (Fin (n + 1)))
        (y : EuclideanSpace ℂ (Fin (n + 1))) ≠ 0) →
        (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere A ≤
          (volume : Measure (EuclideanSpace ℂ (Fin (n + 1)))).toSphere
            {x | 1 / 2 < ‖(x : EuclideanSpace ℂ (Fin (n + 1))) 0‖ ^ 2} := by
  sorry

end OMA.S_mo_78602
