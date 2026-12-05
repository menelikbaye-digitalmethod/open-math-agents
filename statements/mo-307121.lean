import Mathlib

open scoped Pointwise

namespace OMA.S_mo_307121

abbrev Plane := ℝ × ℝ

def lineValue (a b : ℝ) (x : Plane) : ℝ := a * x.1 + b * x.2

def halfPlane (a b c : ℝ) : Set Plane := {x | lineValue a b x ≤ c}

def corners (S : Set Plane) : Set Plane :=
  {x | x ∈ frontier S ∧ ¬ ∃ (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ frontier S, dist y x < r → lineValue a b y = lineValue a b x}

theorem main : ∀ (m n : ℕ) (P : Fin m → Set Plane) (Q : Fin n → Set Plane)
    (a b c : (Fin m × Fin n) × Fin 9 → ℝ),
    (∀ k, a k ≠ 0 ∨ b k ≠ 0) →
    (∀ i j, P i + Q j = ⋂ k : Fin 9, halfPlane (a ((i, j), k))
      (b ((i, j), k)) (c ((i, j), k))) →
    let S := (⋃ i, P i) + (⋃ j, Q j)
    (corners S).Finite ∧ (corners S).ncard ≤ (9 * m * n) ^ 2 := by
  sorry

end OMA.S_mo_307121
