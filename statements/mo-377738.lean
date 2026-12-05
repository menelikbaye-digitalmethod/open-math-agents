import Mathlib

namespace OMA.S_mo_377738

noncomputable section

/-- Coordinates on the universal cover of the standard flat two-torus. -/
abbrev Plane := ℝ × ℝ

/-- The pullback `a dx + b dy` of a C¹ torus 1-form has C¹, doubly periodic coefficients. -/
structure TorusForm where
  coeff : Plane → Plane
  smooth : ContDiff ℝ 1 coeff
  period_x : ∀ x y : ℝ, coeff (x + 1, y) = coeff (x, y)
  period_y : ∀ x y : ℝ, coeff (x, y + 1) = coeff (x, y)

abbrev UnitSquare := Set.Icc ((0, 0) : Plane) (1, 1)

/-- On the compact fundamental square, the compact-open topologies on the
coefficients and their first derivatives give the C¹ topology. -/
def c1Data (α : TorusForm) :
    C(UnitSquare, Plane) × C(UnitSquare, Plane →L[ℝ] Plane) :=
  (⟨fun p => α.coeff p, α.smooth.continuous.comp continuous_subtype_val⟩,
   ⟨fun p => fderiv ℝ α.coeff p,
     (α.smooth.continuous_fderiv one_ne_zero).comp continuous_subtype_val⟩)

instance : TopologicalSpace TorusForm :=
  TopologicalSpace.induced c1Data inferInstance

/-- Evaluation of a constant coefficient pair on ∂ₓ + s ∂ᵧ. -/
def evaluate (s : ℝ) (c : Plane) : ℝ := c.1 + s * c.2

/-- Evaluation of the standard oriented Hodge star on ∂ₓ + s ∂ᵧ. -/
def starEvaluate (s : ℝ) (c : Plane) : ℝ := s * c.1 - c.2

/-- The author’s set, expressed on the universal cover. Closedness is ∂ₓ b = ∂ᵧ a. -/
def admissible (s : ℝ) : Set TorusForm :=
  {α | (∀ p, (fderiv ℝ α.coeff p (1, 0)).2 = (fderiv ℝ α.coeff p (0, 1)).1) ∧
       (∀ p, evaluate s (α.coeff p) = 1) ∧
       (∀ p, |starEvaluate s (α.coeff p)| ≤ 1)}

def coefficients (s t : ℝ) : Plane :=
  ((1 + s * t) / (1 + s ^ 2), (s - t) / (1 + s ^ 2))

def constantForm (c : Plane) : TorusForm :=
  ⟨fun _ => c, contDiff_const, fun _ _ => rfl, fun _ _ => rfl⟩

/--
Ali Taghavi, MathOverflow, https://mathoverflow.net/questions/377738.
For the irrational Kronecker field ∂ₓ + s ∂ᵧ, the specified set of bounded,
normalized, closed 1-forms is compact in C¹, with the two constant forms
having Hodge-star evaluations −1 and 1 as its extreme points. Its homeomorphism
type is the same closed interval for every irrational slope. Extreme points
are computed in the vector space of coefficient functions on the cover.
-/
theorem main : ∀ s : ℝ, Irrational s →
    IsCompact (admissible s) ∧
    (TorusForm.coeff '' admissible s).extremePoints ℝ =
      {(constantForm (coefficients s (-1))).coeff, (constantForm (coefficients s 1)).coeff} ∧
    Nonempty (↥(admissible s) ≃ₜ ↥(Set.Icc (-1 : ℝ) 1)) := by sorry

end

end OMA.S_mo_377738
