import Mathlib

/-!
# A111497: Difference between successive terms of floor(10^n/Li(10^n) - 1).

Source: https://oeis.org/A111497
Credit: @jsnider3

10^n/Li(10^n) - 1 is the ratio of estimated composite numbers less than 10^n to the estimated prime numbers less than 10^n. Conjecture: 2 and 3 are the only numbers in this sequence. — Cino Hilliard, Nov 16 2005 (entry author and date).

Conventions:
* Offset 1. The PARI loop advances by two. The listed terms use the pairs of exponents (1,2), (3,4), (5,6), ... . Taking every adjacent difference would begin 2,2,3.
* The formula field specifies the real logarithmic integral with lower endpoint 2. The PARI exponential-integral convention differs by a constant. Both give the listed initial differences.
* Take the integer floor before subtracting. The set of values on the published domain equals {2,3}.
-/

namespace OMA.S_oeis_a111497

noncomputable def logIntegral (x : ℝ) : ℝ := ∫ t in (2 : ℝ)..x, 1 / Real.log t

noncomputable def level (k : ℕ) : ℤ :=
  let x := (10 : ℝ) ^ k
  ⌊x / logIntegral x - 1⌋

noncomputable def a (n : ℕ) : ℤ := level (2 * n) - level (2 * n - 1)

theorem main : Set.image a (Set.Ici 1) = ({2, 3} : Set ℤ) := by
  sorry

end OMA.S_oeis_a111497
