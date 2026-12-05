import Mathlib

/-!
# A340615: the variants with m > 1 are not permutations

Source: https://oeis.org/A340615
Credit: @ivillar

Status: open conjecture (Thomas Scheuerle, Jan 13 2021; stated without proof in a comment).

A340615 (offset 0): a(n) = k/2 if k is even, otherwise (3k+1)/2, where k = n + floor((n+1)/5);
a permutation of the nonnegative integers related to the Collatz function A014682;
data 0, 2, 1, 5, 8, 3, 11, 4, 14, 17, 6, ...

Claim (comment in the entry): if we generate new sequences by including a variable m into the
definition of the original sequence, k = n+floor((n+1)/m*5), a(n) = k/2 if k is even, otherwise
(3k+1)/2, then the sequences with m > 1 are not permutations (and are in some sense
intermediates between A014682 and the original sequence).

Formalization: floor((n+1)/m*5) is read as floor((n+1)/(m*5)), the reading under which m = 1
gives back A340615 and large m approach A014682. The variable m is any real number m > 1 (this
includes every integer m >= 2); `f m` is the sequence n -> a_m(n) on the nonnegative integers,
and not being a permutation means that it is not a bijection of the natural numbers.
-/

namespace OMA.S_oeis_a340615

/-- k = n + floor((n+1)/(m*5)). -/
noncomputable def kk (m : ℝ) (n : ℕ) : ℕ := n + ⌊((n : ℝ) + 1) / (m * 5)⌋₊

/-- a_m(n) = k/2 if k is even, otherwise (3k+1)/2. -/
noncomputable def f (m : ℝ) (n : ℕ) : ℕ :=
  if kk m n % 2 = 0 then kk m n / 2 else (3 * kk m n + 1) / 2

/-- For every m > 1 the sequence a_m is not a permutation of the nonnegative integers. -/
theorem main : ∀ m : ℝ, 1 < m → ¬ Function.Bijective (f m) := by
  sorry

end OMA.S_oeis_a340615
