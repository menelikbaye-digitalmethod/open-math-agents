import Mathlib

/-!
# A second parametric Erdős–Straus family (OEIS A213686)

Source: https://oeis.org/A213686
Formalization: AI-generated with Devin (model SWE-2.1 XHigh), submitted by @Ciphore.

OEIS A213686 lists values of `13 + 24*k + 20*t + 32*k*t` for nonnegative integers `k,t`. The entry
gives an Erdős–Straus decomposition for every such value `p`:

`4/p = 1/(6*k+8*k*t+4+6*t)`
`+ 1/(p*(5+8*k)*(3*k+4*k*t+2+3*t))`
`+ 1/(2*(5+8*k)*(3*k+4*k*t+2+3*t))`.

Formalized: the displayed parametric rational identity, including positivity of the integers and
denominators involved. NOT formalized: the complete Erdős–Straus conjecture, the ordering of the
three unit fractions, or the sequence's connection with Pythagorean triples.
-/

namespace OMA.S_oeis_a213686

/-- The quadratic Erdős–Straus parameter family from A213686. -/
def esValue (k t : ℕ) : ℕ :=
  13 + 24 * k + 20 * t + 32 * k * t

/-- The first denominator in the displayed decomposition. -/
def firstDenominator (k t : ℕ) : ℕ :=
  6 * k + 8 * k * t + 4 + 6 * t

/-- The first repeated factor in the second and third denominators. -/
def factorB (k : ℕ) : ℕ :=
  5 + 8 * k

/-- The second repeated factor in the second and third denominators. -/
def factorC (k t : ℕ) : ℕ :=
  3 * k + 4 * k * t + 2 + 3 * t

/-- The parametric positive-integer Erdős–Straus decomposition displayed in A213686. -/
theorem main : ∀ k t : ℕ,
    0 < esValue k t ∧
    0 < firstDenominator k t ∧
    (4 / (esValue k t : ℚ)) =
      1 / (firstDenominator k t : ℚ) +
      1 / ((esValue k t : ℚ) * (factorB k : ℚ) * (factorC k t : ℚ)) +
      1 / (2 * (factorB k : ℚ) * (factorC k t : ℚ)) := by
  sorry

end OMA.S_oeis_a213686
