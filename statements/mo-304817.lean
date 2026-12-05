import Mathlib

/-! Source: https://mathoverflow.net/questions/304817 -/

open scoped BigOperators

namespace OMA.S_mo_304817

def normSq {n : ℕ} (z : Fin n → ℤ) : ℤ := ∑ i, z i ^ 2

def admissible {n : ℕ} (r : ℝ) (z : Fin n → ℤ) : Prop :=
  0 < normSq z ∧ (normSq z : ℝ) ≤ r ^ 2

noncomputable def score {n : ℕ} (x : Fin n → ℝ) (z : Fin n → ℤ) : ℝ :=
  (∑ i, x i * (z i : ℝ)) / Real.sqrt (normSq z : ℝ)

/-- The proposed search over coordinatewise nearest-integer roundings of a ray.
For a unit direction, maximizing the score minimizes the squared distance
to the normalized lattice point. The zero lattice point has no normalization. -/
theorem main : ∀ (n : ℕ) (x : Fin n → ℝ) (r : ℝ),
    (∑ i, x i ^ 2) = 1 → 0 < r →
    (∃ z : Fin n → ℤ, admissible r z) →
    ∃ y : Fin n → ℤ, admissible r y ∧
      (∀ z : Fin n → ℤ, admissible r z → score x z ≤ score x y) ∧
      ∃ t : ℝ, 0 ≤ t ∧ ∀ i, |t * x i - (y i : ℝ)| ≤ 1 / 2 := by sorry

end OMA.S_mo_304817
