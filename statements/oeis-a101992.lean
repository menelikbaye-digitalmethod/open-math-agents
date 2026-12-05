import Mathlib

/-!
# A101992: Numerator of Sum_{i=2..n} (-1)^i/(i*phi(i)).

Source: https://oeis.org/A101992
Credit: @xor2k

Orges Leka (Dec 23 2004), in the comments of A101992:
  I conjecture that there exists a limit for Sum_{i>=2} (-1)^i/(i*phi(i)) which is ca. 0.558.

Conventions:
* `s n` is the rational prefix sum `∑_{i=2..n} (-1)^i / (i * φ(i))` (φ = `Nat.totient`), and
  `a n = (s n).num` is A101992 (offset 2), exactly the name of the entry.
* The claim is about the sequence of prefix sums `s n` (cast to ℝ): it converges, and its limit
  `L` is ca. 0.558. The true value is 0.5592286807... (Amiram Eldar, formula section:
  `1 - A065484/5`), so 'ca. 0.558' is correct only to about two decimals; it is stated as
  `|L - 0.558| ≤ 0.002`, i.e. `0.556 ≤ L ≤ 0.560`.

Numerical check: a Python copy of the definition gives 1, 1, 11, 49, 59, 131, 559, 14533,
15289, 33031, 34417, 441877, 452173, 2224829, 9034451, 152504587, 155227307, 2932982513,
2967901397, 2945730677, ... for n = 2, 3, ...; compared with DATA: identical for all 28 terms.
-/

open Filter Topology

namespace OMA.S_oeis_a101992

/-- The prefix sum `∑_{i=2..n} (-1)^i / (i * φ(i))`. -/
def s (n : ℕ) : ℚ := ∑ i ∈ Finset.Icc 2 n, (-1 : ℚ) ^ i / (i * Nat.totient i)

/-- A101992: the numerator of `s n` (offset 2). -/
def a (n : ℕ) : ℤ := (s n).num

/-- Leka's conjecture: the prefix sums converge, to a limit that is ca. 0.558. -/
theorem main : ∃ L : ℝ, Tendsto (fun n : ℕ => (s n : ℝ)) atTop (𝓝 L) ∧
    |L - 0.558| ≤ 0.002 := by
  sorry

end OMA.S_oeis_a101992
