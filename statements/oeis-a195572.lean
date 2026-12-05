import Mathlib

/-!
# OEIS A195572: linear recurrence for the numerators of Pythagorean approximations to 1/5

Source: https://oeis.org/A195572 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Entry A195572 (offset 1): Numerators b(n) of Pythagorean approximations b(n)/a(n) to 1/5.
Data: 0, 9, 11, 20, 819, 1221, 2020, 83629, ... Comments: see A195500 for discussion and list of
related sequences; see A195571 for the Mathematica program. Conjecture: satisfies a linear
recurrence having signature (0, 0, 101, 0, 0, 101, 0, 0, -1) (Harvey P. Dale, Jun 13 2025).
The program of A195571 (Peter J. C. Moses, Sep 02 2011) takes, for r = 1/5, the n-th convergent
p/q of the continued fraction of r + sqrt(1 + r^2) = (1 + sqrt(26))/5 = [1; 4, 1, 1, 4, 1, 1, ...],
forms the fraction (p^2 - q^2)/(2*p*q), and returns its denominator a(n) and numerator b(n).

Formalization notes:
* The continued fraction terms are c(0) = 1 and then 4, 1, 1 repeating. P(n) and Q(n) are the
  numerator and denominator of the convergent with n terms (n >= 1), by the standard recurrences
  with P(0) = 1, Q(0) = 0.
* b(n) is the numerator, in lowest terms, of ((P(n)^2 - Q(n)^2) / (2*P(n)*Q(n))), as a rational.
* The recurrence is stated for the entry's offset 1: b(n) = 101*b(n-3) + 101*b(n-6) - b(n-9)
  for every n >= 10.
* Controls from the entry: b(1), ..., b(4) = 0, 9, 11, 20.
-/

namespace OMA.S_oeis_a195572

/-- The continued fraction terms of (1 + sqrt(26))/5 = [1; 4, 1, 1, 4, 1, 1, ...]. -/
def c (k : ℕ) : ℕ := if k = 0 then 1 else if (k - 1) % 3 = 0 then 4 else 1

/-- Numerators of the convergents (shifted so that `P 1` is the first convergent numerator). -/
def P : ℕ → ℕ
  | 0 => 1
  | 1 => c 0
  | (k + 2) => c (k + 1) * P (k + 1) + P k

/-- Denominators of the convergents (shifted so that `Q 1` is the first convergent denominator). -/
def Q : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (k + 2) => c (k + 1) * Q (k + 1) + Q k

/-- A195572(n): the numerator of (p^2 - q^2)/(2*p*q) for the n-th convergent p/q. -/
def b (n : ℕ) : ℤ := (((P n : ℚ) ^ 2 - (Q n : ℚ) ^ 2) / (2 * P n * Q n)).num

example : b 1 = 0 ∧ b 2 = 9 ∧ b 3 = 11 ∧ b 4 = 20 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [b, P, Q, c]

/-- The conjectured recurrence with signature (0, 0, 101, 0, 0, 101, 0, 0, -1). -/
theorem main : ∀ n : ℕ, 10 ≤ n → b n = 101 * b (n - 3) + 101 * b (n - 6) - b (n - 9) := by
  sorry

end OMA.S_oeis_a195572
