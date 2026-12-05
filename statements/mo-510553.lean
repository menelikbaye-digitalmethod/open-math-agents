import Mathlib
/-! # Intersection of a large number of high-dimensional, quadratic, semialgebraic sets
Source: https://mathoverflow.net/questions/510553

A worst-case obstruction: 3-CNF reduces to real feasibility with n+m coordinates and n+2m quadratic equations with integer coefficients. -/
namespace OMA.S_mo_510553
abbrev Lit (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Lit n × Lit n × Lit n

def holds {n} (b : Fin n → Bool) (l : Lit n) := b l.1 = l.2

def val {n} (x : Fin n → ℝ) (l : Lit n) := if l.2 then x l.1 else 1 - x l.1

theorem main : ∀ (n m : ℕ) (C : Fin m → Clause n),
    (∃ b : Fin n → Bool, ∀ j, holds b (C j).1 ∨ holds b (C j).2.1 ∨ holds b (C j).2.2) ↔
    ∃ (x : Fin n → ℝ) (y : Fin m → ℝ), (∀ i, x i * (x i - 1) = 0) ∧
      ∀ j, y j = (1 - val x (C j).1) * (1 - val x (C j).2.1) ∧ y j * (1 - val x (C j).2.2) = 0 := by sorry
end OMA.S_mo_510553
