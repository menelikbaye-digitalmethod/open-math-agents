import Mathlib

/-!
# A089677 and the second inverse column of a power-sum coefficient matrix

Source: https://oeis.org/A089677

Gottfried Helms identifies A089677 with the unsigned second column of the inverse
of the coefficient matrix of the difference polynomials for the Erdős power-sum
problem. The row for exponent m represents the polynomial whose value at n is
the sum of k^m for k from 1 to n, minus (n+1)^m.

Formalization notes:
* Section 1.7 of Helms's discussion at
  https://go.helms-net.de/math/binomial_new/10_1_Erdoes.pdf
  prepends the row of the constant polynomial 1. The following rows start at exponent
  zero, and the columns start with the constant coefficient. We use the unscaled
  rational coefficient matrix. Its leading square blocks represent the infinite
  triangular inverse entry by entry.
* The Bernoulli polynomial difference represents the inclusive power sum. Evaluating
  it at n+1 and subtracting its value at 1 sums the powers from 1 to n.
* The sequence is defined by the entry's formula (A000670(n) - (-1)^n)/2.
  The exponential generating function of A000670 is 1/(2-exp(x)).
* Exact rational interpolation at natural inputs and triangular substitution both
  reproduce the first eleven terms when compared with the listed values and the
  sequence formula.

A disproof would give a block and a row whose second inverse-column entry has a
different absolute value from the sequence term.
-/

namespace OMA.S_oeis_a089677

open Polynomial

noncomputable def difference (m : ℕ) : Polynomial ℚ :=
  C ((m + 1 : ℚ)⁻¹) *
    ((Polynomial.bernoulli (m + 1)).comp (1 + X) - C ((Polynomial.bernoulli (m + 1)).eval 1)) -
    (1 + X) ^ m

noncomputable def row : ℕ → Polynomial ℚ
  | 0 => 1
  | m + 1 => difference m

noncomputable def coefficientMatrix (N : ℕ) : Matrix (Fin (N + 2)) (Fin (N + 2)) ℚ :=
  fun i j => (row i.val).coeff j.val

noncomputable def fubiniSeries : PowerSeries ℚ :=
  (2 - PowerSeries.exp ℚ)⁻¹

noncomputable def fubini (n : ℕ) : ℚ :=
  PowerSeries.coeff n fubiniSeries * n.factorial

noncomputable def sequence (n : ℕ) : ℚ :=
  (fubini n - (-1) ^ n) / 2

theorem main : ∀ (N : ℕ) (i : Fin (N + 2)),
    |((coefficientMatrix N)⁻¹) i 1| = sequence i.val := by
  sorry

end OMA.S_oeis_a089677
