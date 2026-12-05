import Mathlib

/-! # Hopf fibration inside the retraction of ℝ⁴ minus a line?
https://mathoverflow.net/questions/24748

Use polar coordinates on the first three coordinates of the complement:
`(direction, radius, height) ∈ S² × (0,∞) × ℝ`. The displayed existential is a
fully algebraic certificate: the three Hopf coordinates together with two
additional coordinates have injective differential on every tangent 3-plane of
S³, and the first additional coordinate is positive there.
-/
namespace OMA.S_mo_24748
open MvPolynomial
abbrev P := MvPolynomial (Fin 4) ℝ
noncomputable def D (x w : Fin 4 → ℝ) (p : P) : ℝ :=
  ∑ i, w i * eval x (pderiv i p)
noncomputable def H₁ : P := C 2 * (X 0 * X 2 + X 1 * X 3)
noncomputable def H₂ : P := C 2 * (X 1 * X 2 - X 0 * X 3)
noncomputable def H₃ : P := X 0 * X 0 + X 1 * X 1 - X 2 * X 2 - X 3 * X 3

theorem main : ∃ r h : P, ∀ x : Fin 4 → ℝ, (∑ i, x i ^ 2) = 1 →
    0 < eval x r ∧ ∀ w : Fin 4 → ℝ, (∑ i, x i * w i) = 0 →
    D x w H₁ = 0 → D x w H₂ = 0 → D x w H₃ = 0 → D x w r = 0 → D x w h = 0 → w = 0 := by sorry
end OMA.S_mo_24748
