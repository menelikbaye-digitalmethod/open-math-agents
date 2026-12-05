import Mathlib

/-!
# Counting in base phi + 1

The question considers real numbers written with digits in base b = phi + 1,
where phi is the golden ratio, and lists the start of the count:
1, 2, 10.1, 11.1, 12.1, 20.2, 100.01 (for the integers 1 to 7). This statement
formalizes exactly these listed expansions: with b = phi + 1, the digit
strings 1, 2, 10.1, 11.1, 12.1, 20.2, 100.01 (digits after the point are
weighted by negative powers of b) have the values 1, 2, 3, 4, 5, 6, 7. The
general claim that every integer is a palindrome in this base, and the storage
discussion, are not formalized.

Source: https://mathoverflow.net/questions/451828

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_451828

theorem main :
    let b : ℝ := (1 + Real.sqrt 5) / 2 + 1
    (1 : ℝ) = 1 ∧
    (2 : ℝ) = 2 ∧
    (1 * b ^ 1 + 0 * b ^ 0 + 1 * b⁻¹ = 3) ∧
    (1 * b ^ 1 + 1 * b ^ 0 + 1 * b⁻¹ = 4) ∧
    (1 * b ^ 1 + 2 * b ^ 0 + 1 * b⁻¹ = 5) ∧
    (2 * b ^ 1 + 0 * b ^ 0 + 2 * b⁻¹ = 6) ∧
    (1 * b ^ 2 + 0 * b ^ 1 + 0 * b ^ 0 + 0 * b⁻¹ + 1 * (b⁻¹) ^ 2 = 7) := by sorry

end OMA.S_mo_451828
