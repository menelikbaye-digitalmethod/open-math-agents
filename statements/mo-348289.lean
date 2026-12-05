import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# A characterization of round sphere

Source: https://mathoverflow.net/questions/348289 (2019).
Credit: @yhay81

The question asks whether a compact Riemannian manifold `M` embedded in `ℝ^{k+1}` with
`d_g(x,y) = d_g(z,w) ⟺ |x - y| = |z - w|` must be a round sphere. A comment notes that this
would be false for a `1`-dimensional manifold embedded in `ℝ⁴`, "as with
`{(5 sin t, 5 cos t, sin 2t, cos 2t)}`, which has the property but is not a circle."

Stated here: that comment, for `γ(t) = (5 sin t, 5 cos t, sin 2t, cos 2t)`.
(1) The property: the curve has constant speed `√29` and period `2π`, so its intrinsic (arc
length) distance is `d(s, t) = √29 · arccos(cos(s - t))` (`arccos ∘ cos` is the distance of
`s - t` to `2πℤ`); the claim is `|γ(s) - γ(t)| = |γ(s') - γ(t')| ⟺ d(s,t) = d(s',t')`.
The formula for `d` is used as a definition and is not derived here from the length of
curves.
(2) It is not a circle: the image of `γ` is contained in no affine plane (an affine subspace
of dimension at most `2`), while every circle is.

Not stated here: the question itself, and the quaternion example of another comment.
-/

namespace OMA.S_mo_348289

/-- The curve `γ(t) = (5 sin t, 5 cos t, sin 2t, cos 2t)` in `ℝ⁴`. -/
noncomputable def γ (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[5 * Real.sin t, 5 * Real.cos t, Real.sin (2 * t), Real.cos (2 * t)]

/-- The intrinsic distance on the closed curve `γ` (speed `√29`, period `2π`). -/
noncomputable def dγ (s t : ℝ) : ℝ := Real.sqrt 29 * Real.arccos (Real.cos (s - t))

/-- Equal intrinsic distances iff equal chord lengths, and `γ` is not planar. -/
theorem main :
    (∀ s t s' t' : ℝ, dist (γ s) (γ t) = dist (γ s') (γ t') ↔ dγ s t = dγ s' t') ∧
      ¬ ∃ P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 4)),
          Module.finrank ℝ P.direction ≤ 2 ∧ ∀ t, γ t ∈ P := by
  sorry

end OMA.S_mo_348289
