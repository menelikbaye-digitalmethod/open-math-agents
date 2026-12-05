import Mathlib

/-! Source: https://mathoverflow.net/questions/301329 -/

namespace OMA.S_mo_301329

def realMatrix {I : Type*} (A : Matrix I I ℤ) : Matrix I I ℝ :=
  fun i j => (A i j : ℝ)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ) (t : ℤ),
    (∀ i j, 0 ≤ A i j) → (∀ i, ∑ j, A i j = t) → (∀ j, ∑ i, A i j = t) →
    (∀ i j, ∃ s : Fin (n+1), ∀ r, A r j = A (r+s) i) →
    (∀ j, Function.Injective (fun r => A r j)) → (realMatrix A).det ≠ 0 →
    ∀ x : Fin (n+1) → ℝ, x ∈ convexHull ℝ (Set.range (realMatrix A).col) ↔
      (∀ i, 0 ≤ ((realMatrix A)⁻¹.mulVec x) i) ∧ ∑ i, ((realMatrix A)⁻¹.mulVec x) i = 1 := by sorry

end OMA.S_mo_301329
