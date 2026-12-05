import Mathlib

/-!
# Real circles tangent to three conics

Conjecture 1.4 of Breiding, Lindberg, Ong and Sommer.
https://arxiv.org/abs/2211.06876
Credit: @marcusbuffett
-/

namespace OMA.S_arxiv_2211_06876

abbrev Conic := Fin 6 → ℝ
abbrev Arrangement := Fin 3 → Conic
abbrev Circle := Fin 3 → ℝ

def conicValue (q : Conic) (x y : ℝ) : ℝ :=
  q 0 * x * x + q 1 * x * y + q 2 * y * y + q 3 * x + q 4 * y + q 5

def gradientX (q : Conic) (x y : ℝ) : ℝ := 2 * q 0 * x + q 1 * y + q 3
def gradientY (q : Conic) (x y : ℝ) : ℝ := q 1 * x + 2 * q 2 * y + q 4

def Smooth (q : Conic) : Prop :=
  ∀ x y : ℝ, conicValue q x y = 0 → gradientX q x y ≠ 0 ∨ gradientY q x y ≠ 0

/-- The third circle coordinate is its squared radius. A tangency is a common
point at which the two nonzero normals are parallel. -/
def Tritangent (q : Arrangement) (c : Circle) : Prop :=
  0 < c 2 ∧ ∀ i, ∃ x y : ℝ,
    (x - c 0) ^ 2 + (y - c 1) ^ 2 = c 2 ∧ conicValue (q i) x y = 0 ∧
    (gradientX (q i) x y ≠ 0 ∨ gradientY (q i) x y ≠ 0) ∧
    (x - c 0) * gradientY (q i) x y - (y - c 1) * gradientX (q i) x y = 0

/-- For general real conics the maximum number of tritangent circles is 136.
Genericity is expressed by a dense open set of arrangements, excluding
exceptional configurations with coincident tangencies or families of circles. -/
theorem main : ∃ U : Set Arrangement, IsOpen U ∧ Dense U ∧
    (∀ q ∈ U, ∀ i, Smooth (q i)) ∧
    (∃ q ∈ U, ∃ f : Fin 136 → Circle, Function.Injective f ∧ ∀ i, Tritangent q (f i)) ∧
    (∀ q ∈ U, ∀ f : Fin 137 → Circle, (∀ i, Tritangent q (f i)) → ¬ Function.Injective f) := by sorry

end OMA.S_arxiv_2211_06876
