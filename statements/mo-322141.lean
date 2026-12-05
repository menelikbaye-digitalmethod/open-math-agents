import Mathlib

/-! Source: https://mathoverflow.net/questions/322141 -/

namespace OMA.S_mo_322141

open Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def quartic (n m : ℕ) (M : Fin m → Matrix (Fin n) (Fin n) ℝ) (x : Space n) : ℝ :=
  ∑ k, (∑ i, ∑ j, x i * M k i j * x j) ^ 2

noncomputable def normSquare (n : ℕ) (x : Space n) : ℝ := ‖x‖ ^ 2

/-- The quartic optimization has a nonconvex feasible set. Its maximum is attained and equals the greatest objective value on the constrained stationary set. -/
theorem main : ∀ (n m : ℕ), 0 < n → ∀ M : Fin m → Matrix (Fin n) (Fin n) ℝ,
  let sphere := {x : Space n | normSquare n x = 1}
  let q := quartic n m M
  ¬ Convex ℝ sphere ∧
  ∃ x ∈ sphere, IsGreatest (q '' sphere) (q x) ∧
    IsGreatest (q '' {y ∈ sphere | ∃ c : ℝ,
      fderiv ℝ q y = c • fderiv ℝ (normSquare n) y}) (q x) := by sorry

end OMA.S_mo_322141
