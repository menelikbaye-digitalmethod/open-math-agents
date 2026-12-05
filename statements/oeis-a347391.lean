import Mathlib

/-!
# OEIS A347391: finiteness conjecture

Source: https://oeis.org/A347391
Credit: @max-otc

A347391 lists the numbers k such that sigma(k) is the sibling of k in the Doudna tree (A005940), or a descendant of that sibling. The conjecture is that this sequence is finite.
Conventions: the Doudna tree is indexed from 0 with doudna 0 = 1, doudna (2n) = A003961 (doudna n) and doudna (2n+1) = 2 * doudna n. This agrees with A005940 shifted by one. The sibling of the node with index i >= 2 has index i xor 1. A descendant of the node with index s has an index j with j / 2^d = s for some d >= 0, and d = 0 gives the sibling itself. Index 0 and index 1 (the values 1 and 2) have no sibling, so they are excluded by requiring i >= 2.
-/

namespace OMA.S_oeis_a347391

/-- A003961: replace each prime factor by the next prime, keeping exponents. -/
noncomputable def A003961 (n : ℕ) : ℕ :=
  n.factorization.prod fun p e => (Nat.nth Nat.Prime (Nat.count Nat.Prime p + 1)) ^ e

/-- The Doudna tree, indexed from 0: value 1 at the root, even index 2n gives A003961 of the value at n, odd index 2n+1 gives twice the value at n. -/
noncomputable def doudna (n : ℕ) : ℕ :=
  if h : n = 0 then 1
  else if n % 2 = 0 then A003961 (doudna (n / 2))
  else 2 * doudna (n / 2)
decreasing_by all_goals omega

/-- The set of numbers k such that sigma(k) is the sibling of k in the Doudna tree or a descendant of that sibling. -/
def S : Set ℕ :=
  {k | 0 < k ∧ ∃ i j d : ℕ, 2 ≤ i ∧ doudna i = k ∧
    doudna j = ArithmeticFunction.sigma 1 k ∧ j / 2 ^ d = i ^^^ 1}

theorem main : S.Finite := by
  sorry

end OMA.S_oeis_a347391
