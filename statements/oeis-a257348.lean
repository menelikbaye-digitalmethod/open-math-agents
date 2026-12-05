import Mathlib

/-!
# A257348: Repeatedly applying the map x -> sigma(x) partitions the natural numbers into a
number of disjoint trees; sequence gives the (conjectural) list of minimal representatives of
these trees.

Source: https://oeis.org/A257348
Credit: @trnorga

Conjecture (comment in A257348): the trajectories of 2 (A007497) and 5 (A051572) under
repeated application of the map `x -> sigma(x)` (cf. A000203) are disjoint.

Conventions:
* `sigma n` is the sum of the positive divisors of `n` (OEIS A000203), so `sigma 1 = 1`;
* the trajectory of `c` is the set of iterates `sigma^[k] c` for `k >= 0`, i.e. it contains `c`
  itself;
* the two trajectories are disjoint when no iterate of 2 equals an iterate of 5.

Remark (not part of the statement): the entry additionally conjectures that the listed terms
`1, 2, 5, 16, 19, 27, ...` are the minimal representatives of pairwise disjoint sigma-trees.
The sharp open claim recorded here is the disjointness of the two trajectories of 2 and 5.
-/

namespace OMA.S_oeis_a257348

/-- `sigma n`: the sum of the positive divisors of `n` (OEIS A000203). -/
def sigma (n : ℕ) : ℕ := ∑ d ∈ n.divisors, d

/-- The conjecture: the sigma-trajectories of 2 and of 5 are disjoint. -/
theorem main : ∀ i j : ℕ, (sigma^[i]) 2 ≠ (sigma^[j]) 5 := by
  sorry

end OMA.S_oeis_a257348
