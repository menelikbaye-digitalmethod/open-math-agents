import Mathlib

/-!
# Coordinate operations for constructions with an Archimedean spiral

Source: https://mathoverflow.net/questions/393600
Credit: @romechenko

The spiral is fixed, with origin, initial ray and unit scale given by the
two starting points. Its polar parameter is nonnegative. Its tangents are
available at constructed points on the spiral. The coordinate description
uses closure of a real subfield under the roots of the line and circle
intersection equations.
-/

namespace OMA.S_mo_393600

abbrev Point := ℝ × ℝ

noncomputable def spiralPoint (t : ℝ) : Point :=
  (t * Real.cos t, t * Real.sin t)

noncomputable def spiralVelocity (t : ℝ) : Point :=
  (Real.cos t - t * Real.sin t, Real.sin t + t * Real.cos t)

def lineThrough (x y : Point) : Set Point :=
  {z | ∃ t : ℝ, z.1 = x.1 + t * (y.1 - x.1) ∧ z.2 = x.2 + t * (y.2 - x.2)}

def squaredDistance (x y : Point) : ℝ :=
  (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def circle (x : Point) (r₂ : ℝ) : Set Point :=
  {y | squaredDistance x y = r₂}

def spiral : Set Point :=
  {x | ∃ t : ℝ, 0 ≤ t ∧ x = spiralPoint t}

mutual

inductive KnownPoint : Point → Prop where
  | origin : KnownPoint (0, 0)
  | unit : KnownPoint (1, 0)
  | intersection {A B : Set Point} {x : Point} :
      KnownCurve A → KnownCurve B → A ≠ B → x ∈ A → x ∈ B → KnownPoint x

inductive KnownCurve : Set Point → Prop where
  | line {x y : Point} :
      KnownPoint x → KnownPoint y → x ≠ y → KnownCurve (lineThrough x y)
  | compass {x u v : Point} :
      KnownPoint x → KnownPoint u → KnownPoint v →
        KnownCurve (circle x (squaredDistance u v))
  | archimedean : KnownCurve spiral
  | tangent {t : ℝ} : 0 ≤ t → KnownPoint (spiralPoint t) →
      KnownCurve (lineThrough (spiralPoint t) (spiralPoint t + spiralVelocity t))

end

def IsConstructibleLength (r : ℝ) : Prop :=
  ∃ x y : Point, KnownPoint x ∧ KnownPoint y ∧ squaredDistance x y = r ^ 2

/-- A subfield is closed under the operations obtained from the ordinary
constructions and intersections with this fixed spiral. -/
def IsClosedUnderSpiral (K : Subfield ℝ) : Prop :=
  (∀ r : ℝ, r ∈ K → 0 ≤ r → Real.sqrt r ∈ K) ∧
  (∀ t : ℝ, t ∈ K → Real.cos t ∈ K ∧ Real.sin t ∈ K) ∧
  (∀ a b c t : ℝ, a ∈ K → b ∈ K → c ∈ K → (a ≠ 0 ∨ b ≠ 0) → 0 ≤ t →
    a * (t * Real.cos t) + b * (t * Real.sin t) = c → t ∈ K) ∧
  (∀ a b r t : ℝ, a ∈ K → b ∈ K → r ∈ K → 0 ≤ r → 0 ≤ t →
    (t * Real.cos t - a) ^ 2 + (t * Real.sin t - b) ^ 2 = r ^ 2 → t ∈ K)

/-- A signed length is constructible exactly when it lies in every
subfield closed under the explicit coordinate operations. -/
theorem main :
    (∀ r : ℝ, IsConstructibleLength r ↔
      ∀ K : Subfield ℝ, IsClosedUnderSpiral K → r ∈ K) ∧
    IsConstructibleLength Real.pi := by
  sorry

end OMA.S_mo_393600
