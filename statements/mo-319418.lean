import Mathlib

/-!
The question asks for bounds on g₄(n), the largest number of points of the n × n integer grid with
no three on a line and no four on a circle. This file states the case n = 6 of a lower bound: there
are 10 such points, so g₄(6) ≥ 10. Four points lie on one circle or one line exactly when the
in-circle determinant `incircle` below vanishes.

Source: https://mathoverflow.net/questions/319418
-/

namespace OMA.S_mo_319418

/-- `p` is a point of the n × n grid {0, …, n - 1} × {0, …, n - 1}. -/
abbrev InGrid (n : ℕ) (p : ℤ × ℤ) : Prop :=
  0 ≤ p.1 ∧ p.1 < n ∧ 0 ≤ p.2 ∧ p.2 < n

/-- The points p, q, r of ℤ² lie on one line. -/
abbrev Collinear3 (p q r : ℤ × ℤ) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- The in-circle determinant of a, b, c, d: it vanishes exactly when the four points lie on one
circle or one line. -/
def incircle (a b c d : ℤ × ℤ) : ℤ :=
  let x₁ := a.1 - d.1
  let y₁ := a.2 - d.2
  let x₂ := b.1 - d.1
  let y₂ := b.2 - d.2
  let x₃ := c.1 - d.1
  let y₃ := c.2 - d.2
  x₁ * (y₂ * (x₃ ^ 2 + y₃ ^ 2) - (x₂ ^ 2 + y₂ ^ 2) * y₃)
    - y₁ * (x₂ * (x₃ ^ 2 + y₃ ^ 2) - (x₂ ^ 2 + y₂ ^ 2) * x₃)
    + (x₁ ^ 2 + y₁ ^ 2) * (x₂ * y₃ - y₂ * x₃)

/-- On the 6 × 6 grid there are 10 points with no three on a line and no four on a circle. -/
theorem main :
    ∃ S : Finset (ℤ × ℤ), S.card = 10 ∧ (∀ p ∈ S, InGrid 6 p) ∧
      (∀ p ∈ S, ∀ q ∈ S, ∀ r ∈ S, p ≠ q → p ≠ r → q ≠ r → ¬ Collinear3 p q r) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
        a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → incircle a b c d ≠ 0) := by
  sorry

end OMA.S_mo_319418
