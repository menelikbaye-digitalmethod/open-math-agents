import Mathlib

/-! # Rational points on a weighted projective surface
Source: https://mathoverflow.net/questions/313333 -/

namespace OMA.S_mo_313333

abbrev V := Fin 3 → ℚ

structure Coord where
  x : V
  y : ℚ
  hx : x ≠ 0

/-- The weight-one and weight-two scaling on the chart union where x is nonzero. -/
def Coord.scaling : Setoid Coord where
  r p q := ∃ a : ℚ, a ≠ 0 ∧ q.x = a • p.x ∧ q.y = a ^ 2 * p.y
  iseqv := by
    constructor
    · intro p
      exact ⟨1, one_ne_zero, by simp, by simp⟩
    · rintro p q ⟨a, ha, hx, hy⟩
      refine ⟨a⁻¹, inv_ne_zero ha, ?_, ?_⟩
      · rw [hx, smul_smul, inv_mul_cancel₀ ha, one_smul]
      · rw [hy, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha]
        simp
    · rintro p q r ⟨a, ha, hx, hy⟩ ⟨b, hb, hx', hy'⟩
      exact ⟨b * a, mul_ne_zero hb ha, by rw [hx', hx, smul_smul],
        by rw [hy', hy, mul_pow, mul_assoc]⟩

abbrev Weighted := Quotient Coord.scaling

def point (x : V) (y : ℚ) (hx : x ≠ 0) : Weighted :=
  Quotient.mk Coord.scaling ⟨x, y, hx⟩

/-- Rational points of the surface. No point of the surface has all three
weight-one coordinates zero. -/
def Surface (f₁ f₂ : QuadraticForm ℚ V) : Set Weighted :=
  {P | ∃ (x : V) (y : ℚ) (hx : x ≠ 0),
    P = point x y hx ∧ y ^ 2 = f₁ x * f₂ x}

/-- The rational points are precisely the branch points and the images of
rational points on the square-class twists of the intersection of two quadrics.
The twist coordinates (x,u,v) all have ordinary projective weight one;
the map to the weighted surface sends them to (x,d*u*v). -/
theorem main :
    ∀ (f₁ f₂ : QuadraticForm ℚ V) (D : Set ℚ),
      (0 ∉ D) →
      (∀ c : ℚ, c ≠ 0 → ∃! d : ℚ, d ∈ D ∧
        ∃ t : ℚ, t ≠ 0 ∧ c = d * t ^ 2) →
      ∀ P : Weighted, P ∈ Surface f₁ f₂ ↔
        (∃ (x : V) (hx : x ≠ 0), P = point x 0 hx ∧
          (f₁ x = 0 ∨ f₂ x = 0)) ∨
        (∃ (d : ℚ) (x : V) (u v : ℚ) (hx : x ≠ 0),
          d ∈ D ∧ u ≠ 0 ∧ v ≠ 0 ∧
          f₁ x = d * u ^ 2 ∧ f₂ x = d * v ^ 2 ∧
          P = point x (d * u * v) hx) := by
  sorry

end OMA.S_mo_313333
