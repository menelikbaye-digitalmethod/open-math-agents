import Mathlib

/-!
# A292821: Decimal expansion of Product_{k>=1} (1 + exp(-2*Pi*k)).

Source: https://oeis.org/A292821
Credit: @xor2k

Simon Plouffe (Sep 09 2025), in the formula section of A292821:
  Conjecture: Equals Sum_{k>=0} A035457(k) / exp(k*Pi).

The subject of `Equals` is the constant of the entry, which the entry defines by its name as the
infinite product Product_{k>=1} (1 + exp(-2*Pi*k)). So the sentence stated is
  Product_{k>=1} (1 + exp(-2*Pi*k)) = Sum_{k>=0} A035457(k) / exp(k*Pi).
The other formulas of the entry (Equals exp(Pi/12) / 2^(3/8), Equals A259150 / A259149) are
separate sentences without a conjecture mark and are not part of this statement.

Conventions:
* A035457 (offset 0) is defined by its own name: `a n` is the number of partitions of n into
  parts of the form 4*k + 2, that is the number of partitions of n (Mathlib's `Nat.Partition n`:
  multisets of positive integers with sum n) all of whose parts leave remainder 2 modulo 4.
  (The entry also has the comment that this is the number of partitions of n into distinct even
  parts; that comment is not used as the definition, the proof file derives it from Euler's
  partition theorem.)
* The product over k >= 1 is written over the natural numbers k >= 0 with k + 1 in place of k,
  as an unconditional infinite product of real numbers (`tprod`); the series is an unconditional
  infinite sum of real numbers (`tsum`) over k >= 0.
* Review flag: `tprod` and `tsum` have default values (1 and 0) for a divergent family. Here
  both families converge absolutely (all terms are positive, and the proof file establishes
  multipliability and summability on the way), so the equation is the equation of the limits.

Numerical check: a Python copy of the definition of `a` (enumeration of all partitions) gives
1, 0, 1, 0, 1, 0, 2, 0, 2, 0, 3, 0, 4, 0, 5, 0, 6, 0, 8, 0, 10, 0, 12, 0, 15, 0, 18, 0, 22, 0, 27
for n = 0..30, and an equivalent count agrees with the DATA of A035457: identical for the first
80 terms (all terms of the entry). The product (99 factors) and the series (400 terms) agree to
138 decimal places and their digits 1, 0, 0, 1, 8, 7, 0, 9, 4, 3, 1, 2, 3, 2, 7, 9, 8, 8, 6, 4, ...
were compared with the DATA of A292821: identical for the first 105 terms (all terms of the entry).
-/

namespace OMA.S_oeis_a292821

/-- A035457 (offset 0): the number of partitions of n into parts of the form 4*k + 2. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset n.Partition).filter (fun p => ∀ x ∈ p.parts, x % 4 = 2)).card

/-- Plouffe's conjecture: the constant Product_{k>=1} (1 + exp(-2*Pi*k)) equals
Sum_{k>=0} A035457(k) / exp(k*Pi). -/
theorem main : ∏' k : ℕ, (1 + Real.exp (-2 * Real.pi * ((k : ℝ) + 1))) =
    ∑' k : ℕ, (a k : ℝ) / Real.exp ((k : ℝ) * Real.pi) := by
  sorry

end OMA.S_oeis_a292821
