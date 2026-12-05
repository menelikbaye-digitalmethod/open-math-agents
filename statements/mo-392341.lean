import Mathlib

/-! Source: https://mathoverflow.net/questions/392341 -/

namespace OMA.S_mo_392341

open scoped BigOperators

/-- For a nonempty rational polyhedron with rows cleared of denominators, the integer
points have a uniform coordinate bound exactly when there is no nonzero integer
recession direction. Even in dimension one, no bound depending only on the
dimension works for all bounded instances. -/
theorem main :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
      (∃ x : Fin n → ℤ, ∀ i, (∑ j, A i j * x j) ≤ b i) →
      ((∃ B : ℤ, ∀ (x : Fin n → ℤ), (∀ i, (∑ j, A i j * x j) ≤ b i) →
          ∀ j, |x j| ≤ B) ↔
        ¬ ∃ d : Fin n → ℤ, d ≠ 0 ∧ ∀ i, (∑ j, A i j * d j) ≤ 0)) ∧
    ∀ B : ℤ, ∃ (A : Matrix (Fin 2) (Fin 1) ℤ) (b : Fin 2 → ℤ) (x : Fin 1 → ℤ),
      (∀ y, (∀ i, (∑ j, A i j * y j) ≤ b i) ↔ y = x) ∧ B < |x 0| := by sorry

end OMA.S_mo_392341
