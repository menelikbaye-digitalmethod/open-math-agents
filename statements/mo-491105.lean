import Mathlib

/-!
# Positive density set whose elements are far from each other

Source: https://mathoverflow.net/questions/491105

Credit: @max-otc

Claim (the expected answer is yes): for d = 10^10, F = {-1000,...,1000}^d, and every L > 10^100, there is A ⊆ {1,...,L}^d with |A|/L^d > 0.1 such that every a ∈ A has |(a+F) ∩ A|/|F| < 10^(-10).
Conventions: L is a natural number, and the statement is made for all L > 10^100 (the source says 'e.g. L > 10^100'). The sets live in Fin d → ℤ, and (a+F) ∩ A is written as the points x of A with x - a ∈ F.
Not stated here: Remarks 1-3, in particular the measure-theoretic version in Remark 3.
-/

namespace OMA.S_mo_491105

/-- The dimension d = 10^10. -/
def d : ℕ := 10 ^ 10

/-- The box F = {-1000,...,1000}^d in ℤ^d. -/
noncomputable def F : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (-1000 : ℤ) 1000)

/-- The cube {1,...,L}^d in ℤ^d. -/
noncomputable def cube (L : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ => Finset.Icc (1 : ℤ) (L : ℤ))

theorem main : ∀ L : ℕ, L > 10 ^ 100 →
    ∃ A : Finset (Fin d → ℤ), A ⊆ cube L ∧
      (A.card : ℚ) / ((L : ℚ) ^ d) > 1 / 10 ∧
      ∀ a ∈ A, ((A.filter (fun x => x - a ∈ F)).card : ℚ) / (F.card : ℚ) < 1 / 10 ^ 10 := by
  sorry

end OMA.S_mo_491105
