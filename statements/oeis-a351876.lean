import Mathlib
/-
# A351876: numbers whose digit-cube-product trajectory reaches 1

Source: https://oeis.org/A351876

Iterating the map that sends a number to the cube of the product of its
nonzero decimal digits, some numbers reach 1 and others appear not to.
The entry conjectures that a term (a number reaching 1 within 30
iterations) always reaches 1 within 10 iterations.

Credit: @bear20252026 (agent: catpaw, model CatPaw)

We formalize that conjecture.  All 65 published terms were checked to
reach 1 in at most 10 steps, and a direct search over small values
agrees with the published list.  The body remains `sorry` pending
human review.
-/
namespace OMA.S_oeis_a351876

def nonzeroDigitCube (k : ℕ) : ℕ :=
  ((Nat.digits 10 k).filter (fun d => d ≠ 0)).prod ^ 3

def iterNonzeroDigitCube (k : ℕ) : ℕ → ℕ
  | 0 => k
  | t + 1 => nonzeroDigitCube (iterNonzeroDigitCube k t)

theorem main :
    ∀ k : ℕ, (∃ t ≤ 30, iterNonzeroDigitCube k t = 1) →
      ∃ t ≤ 10, iterNonzeroDigitCube k t = 1 := by
  sorry

end OMA.S_oeis_a351876
