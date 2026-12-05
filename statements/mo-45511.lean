import Mathlib

/-!
# Density of values of polynomials in two variables

MathOverflow 45511, asked by Richard Stanley.

Let `f(x, y) ∈ ℚ[x, y]` such that `f(ℤ × ℤ)` is a subset of `ℕ`. Let `g(n)` be the
number of elements of `f(ℤ × ℤ) ∩ {0, 1, ..., n}`. The question asks whether
`g(n) = O(n / sqrt (log n))` always holds.

This file states the conjecture; the proof is left as `sorry` because the question is open.
-/

namespace OMA.S_mo_45511

open Filter Asymptotics

noncomputable section

/-- Evaluate a rational polynomial in two variables at an integer pair. -/
def evalAt (f : MvPolynomial (Fin 2) ℚ) (x y : ℤ) : ℚ :=
  MvPolynomial.eval ![ (x : ℚ), (y : ℚ) ] f

/-- The counting function `g(n)`: the number of distinct nonnegative values at most `n`
attained by `f` on `ℤ × ℤ`. -/
def valueCount (f : MvPolynomial (Fin 2) ℚ) (n : ℕ) : ℕ :=
  Nat.card { m : ℕ // m ≤ n ∧ ∃ x y : ℤ, evalAt f x y = (m : ℚ) }

/-- For every rational polynomial in two variables whose integer values are nonnegative
integers, the counting function is `O(n / sqrt (log n))`. -/
theorem main :
    ∀ (f : MvPolynomial (Fin 2) ℚ),
      (∀ x y : ℤ, ∃ m : ℕ, evalAt f x y = (m : ℚ)) →
      (fun n : ℕ => (valueCount f n : ℝ)) =O[atTop]
        (fun n : ℕ => (n : ℝ) / Real.sqrt (Real.log (n : ℝ))) := by
  sorry

end

end OMA.S_mo_45511
