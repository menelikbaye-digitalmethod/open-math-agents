import Mathlib

/-!
# A121177: Catapolyoctagons (see Cyvin et al. for precise definition).

Source: https://oeis.org/A121177
Credit: @faddat

OEIS A121177 (offset 1) begins 0, 2, 12, 62, 312, 1562, 7812, 39062, 195312, 976562, 4882812,
24414062, 122070312, 610351562, 3051757812, ...

The formula section records the conjecture of Philipp Emanuel Weidmann:
  a(n) = (5^n - 5)/10 for n >= 1,
and the comment of Petros Hadjicostas (Jul 30 2019) says that this conjecture is correct. That
comment gives the definition used here, taken from Eq. (7) and Table I of Cyvin et al. (1997):
the number of unbranched catapolyoctagons of the symmetry C_{2v} with r octagons is
  m_r = (1/2) * (3 - 2*(-1)^r) * 5^(floor(r/2) - 1) - (1/2),
giving 0, 0, 2, 2, 12, 12, 62, 62, 312, 312, 1562, 1562, ... for r = 1, 2, 3, ..., and the
current sequence is this sequence with the repetitions removed.

Interpretation choices. `m r` is the displayed formula, as a rational number; the exponent
floor(r/2) - 1 is an integer (it equals -1 for r = 1), so an integer power is used. The OEIS
term a(n), n >= 1, is taken to be `m (2 * n)`, the n-th distinct value block of m (one also has
m_(2n-1) = m_(2n)); this reproduces the OEIS data 0, 2, 12, 62, 312, ... from n = 1. The
theorem is Weidmann's closed form, stated in the rationals.
-/

namespace OMA.S_oeis_a121177

/-- Cyvin et al., Eq. (7): the number of unbranched catapolyoctagons of symmetry C_{2v} with
`r` octagons. -/
noncomputable def m (r : ℕ) : ℚ :=
  (1 / 2 : ℚ) * (3 - 2 * (-1 : ℚ) ^ r) * (5 : ℚ) ^ (((r / 2 : ℕ) : ℤ) - 1) - 1 / 2

/-- OEIS A121177 with offset 1: `a n = m (2 * n)`. -/
noncomputable def a (n : ℕ) : ℚ := m (2 * n)

/-- Weidmann's conjecture: a(n) = (5^n - 5)/10 for all n >= 1. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a n = ((5 : ℚ) ^ n - 5) / 10 := by
  sorry

end OMA.S_oeis_a121177
