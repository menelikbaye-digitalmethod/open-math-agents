import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Are square configurations the only critical points of the energy on the circle?

Source: https://mathoverflow.net/questions/423552

Let `M = {(x₁, x₂, x₃, x₄) ∈ (S¹)⁴ | all xᵢ are distinct}` and define the Coulomb-type energy
`E : M → ℝ` by

  `E(x₁, x₂, x₃, x₄) = ∑_{i < j} 1 / ‖xᵢ - xⱼ‖`,

where `‖xᵢ - xⱼ‖` is the Euclidean distance in `ℝ²`.

Question: Are square configurations the only critical points of `E` on `M`?

Conventions:
* Points on the unit circle `S¹ ⊂ ℝ²` are represented as pairs `p : ℝ × ℝ` satisfying
  `p.1 ^ 2 + p.2 ^ 2 = 1`.
* Rotating a point `p ∈ S¹` counterclockwise by angle `t` traces the smooth curve
  `β(t) = rotate t p` in `S¹` with `β(0) = p` and `β'(0) = p^⊥ = (-p.2, p.1)`.
  Thus `x` is a critical point of `E` on `(S¹)⁴` precisely when the derivative of
  `t ↦ E (Function.update x i (rotate t (x i)))` at `t = 0` vanishes for every `i : Fin 4`.
* A square configuration is a 4-tuple of points on `S¹` that, up to a permutation `σ` of `Fin 4`,
  is equally spaced by `π / 2` around `S¹`.
-/

namespace OMA.S_mo_423552

/-- A point in `ℝ²` lies on the unit circle `S¹`. -/
def onUnitCircle (p : ℝ × ℝ) : Prop :=
  p.1 ^ 2 + p.2 ^ 2 = 1

/-- Euclidean distance between two points in `ℝ²`. -/
noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- Counterclockwise rotation of a point in `ℝ²` by angle `t`. -/
noncomputable def rotate (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos t * p.1 - Real.sin t * p.2, Real.sin t * p.1 + Real.cos t * p.2)

/-- The pairwise `1 / ‖xᵢ - xⱼ‖` energy of a 4-tuple of points in `ℝ²`. -/
noncomputable def energy (x : Fin 4 → ℝ × ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, if i < j then (euclidDist (x i) (x j))⁻¹ else 0

/-- A 4-tuple of distinct points on `S¹` is a critical point of `energy` on `(S¹)⁴`
if the derivative along each coordinate's tangent direction on `S¹` vanishes. -/
def IsCriticalPoint (x : Fin 4 → ℝ × ℝ) : Prop :=
  (∀ i, onUnitCircle (x i)) ∧
  Function.Injective x ∧
  ∀ i : Fin 4, HasDerivAt (fun t => energy (Function.update x i (rotate t (x i)))) 0 0

/-- Four points on `S¹` form a square configuration if, up to permutation of indices,
they are equally spaced by `π / 2` around the unit circle. -/
def IsSquareConfig (x : Fin 4 → ℝ × ℝ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin 4)) (θ : ℝ),
    ∀ k : Fin 4, x (σ k) = (Real.cos (θ + (k : ℕ) * (Real.pi / 2)),
                             Real.sin (θ + (k : ℕ) * (Real.pi / 2)))

/-- Every critical point of the 4-point `1 / ‖xᵢ - xⱼ‖` energy on the unit circle is a
square configuration. -/
theorem main : ∀ x : Fin 4 → ℝ × ℝ, IsCriticalPoint x → IsSquareConfig x := by
  sorry

end OMA.S_mo_423552
