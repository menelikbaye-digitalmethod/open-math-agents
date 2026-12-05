import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace OMA.S_arxiv_2607_08473

/-- The three edge equations from the m007 census gluing matrix in Lemma 3.2. -/
def m007EdgeEquations (x y z : ℂ) : Prop :=
  x * y ^ 2 * z = 1 ∧
  (1 / (1 - x) ^ 2) * ((x - 1) / x) * (1 / (1 - y)) *
    ((y - 1) ^ 2 / y ^ 2) * (1 / (1 - z) ^ 2) * ((z - 1) / z) = 1 ∧
  x * ((x - 1) / x) * (1 / (1 - y)) * z * ((z - 1) / z) = 1

/-- Lemma 3.2: the reduced equations cut out the m007 shape variety, and their
Jacobian has rank two throughout the variety. The first row is scaled by y⁻¹. -/
theorem main : ∀ (x y z : ℂ), x ≠ 0 → y ≠ 0 → z ≠ 0 →
    x ≠ 1 → y ≠ 1 → z ≠ 1 →
    (m007EdgeEquations x y z ↔ x * y ^ 2 * z = 1 ∧ x * z - x + y - z = 0) ∧
    (x * y ^ 2 * z = 1 → x * z - x + y - z = 0 →
      ∀ a b : ℂ, a * (y * z) + b * (z - 1) = 0 →
        a * (2 * x * z) + b = 0 → a * (x * y) + b * (x - 1) = 0 →
        a = 0 ∧ b = 0) := by
  sorry

end OMA.S_arxiv_2607_08473
