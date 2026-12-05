import Mathlib

/-! Source: https://mathoverflow.net/questions/78205 -/

namespace OMA.S_mo_78205

def axis {n : ℕ} (x : Fin n → ℝ) (i j : Fin n) : ℝ :=
  if j = i then x i else 0

/-- A positive diagonal quadratic ellipsoid passes through a point on
each coordinate axis with the prescribed unit outer normals exactly
when the displayed linear constraints are feasible. The variables
a, b, s describe the uncentered quadratic, and t rescales the normals.
Thus the two-axis question extends to arbitrary positive dimensions. -/
theorem main :
    ∀ (n : ℕ) (x : Fin (n + 1) → ℝ) (u : Fin (n + 1) → Fin (n + 1) → ℝ),
      (∀ i, 0 < x i) → (∀ i, ∑ j, u i j ^ 2 = 1) →
      ((∃ a c t : Fin (n + 1) → ℝ, ∃ r : ℝ, 0 < r ∧
        (∀ j, 0 < a j) ∧
        ∀ i, 0 < t i ∧ (∑ j, a j * (axis x i j - c j) ^ 2) = r ∧
          ∀ j, a j * (axis x i j - c j) = t i * u i j) ↔
      ∃ a b t : Fin (n + 1) → ℝ, ∃ s : ℝ,
        (∀ j, 0 < a j) ∧
        ∀ i, 0 < t i ∧ a i * x i ^ 2 + 2 * b i * x i = s ∧
          ∀ j, a j * axis x i j + b j = t i * u i j) := by sorry

end OMA.S_mo_78205
