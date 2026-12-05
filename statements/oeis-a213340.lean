import Mathlib

/-!
# A parametric Erdős–Straus family for `4k+1` values (OEIS A213340)

Source: https://oeis.org/A213340
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

OEIS A213340 lists values of `5 + 8*t + 12*k + 16*k*t` for nonnegative integers `k,t`. The entry
gives the following Erdős–Straus decomposition for every such value `p`:

`4/p = 1/(2*(2*k+1)*(2+3*t+3*k+4*k*t))`
`+ 1/(2+3*t+3*k+4*k*t)`
`+ 1/(2*p*(2*k+1)*(2+3*t+3*k+4*k*t))`.

Formalized: the displayed parametric rational identity, including positivity of the integers and
denominators involved. NOT formalized: the complete Erdős–Straus conjecture, the ordering of the
three unit fractions, or the sequence's connection with Pythagorean triples.
-/

namespace OMA.S_oeis_a213340

/-- The quadratic Erdős–Straus parameter family from A213340. -/
def esValue (k t : ℕ) : ℕ :=
  5 + 8 * t + 12 * k + 16 * k * t

/-- The repeated nonconstant factor in the displayed decomposition. -/
def middleFactor (k t : ℕ) : ℕ :=
  2 + 3 * t + 3 * k + 4 * k * t

/-- The parametric positive-integer Erdős–Straus decomposition displayed in A213340. -/
theorem main : ∀ k t : ℕ,
    0 < esValue k t ∧
    0 < middleFactor k t ∧
    (4 / (esValue k t : ℚ)) =
      1 / (2 * (2 * k + 1 : ℚ) * (middleFactor k t : ℚ)) +
      1 / (middleFactor k t : ℚ) +
      1 / (2 * (esValue k t : ℚ) * (2 * k + 1 : ℚ) * (middleFactor k t : ℚ)) := by
  sorry

end OMA.S_oeis_a213340
