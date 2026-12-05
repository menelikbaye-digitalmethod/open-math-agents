import Mathlib

/-!
# A038667: Minimal value of |product(A) - product(B)| where A and B are a partition of {1,2,3,...,n}.

Source: https://oeis.org/A038667
Credit: @jsnider3

Formalizes the conjecture of Richard Peterson (Jul 13 2023) recorded in A038667:
The sequence of rational numbers A061057(n)/a(n) has 1 as a limit point.

Conventions:
* A038667 has offset 0. `a n` is the least value of |prod(A) - prod(B)| over the subsets A of
  {1, ..., n}, with B the complementary subset (the empty product is 1). This reproduces the listed
  terms 0, 0, 1, 1, 2, 2, 6, 2, 18, 54, 30, 36, 576, 576, 840, ... for n = 0, ..., 18.
* A061057(n) (offset 1) is y - x where n! = x*y with x <= y and x maximal (`b n`): x is the largest
  divisor of n! with x^2 <= n!. Always A061057(n) <= a(n), since prod(A) and prod(B) are such a
  pair of divisors. (The quotient question that follows the conjecture is not part of it.)
* For n >= 2, n! is not a square, so a(n) > 0 and the ratio is defined. A limit point of the
  sequence is a cluster point: for every positive epsilon and every N there is n >= N with the
  ratio within epsilon of 1. The ratio is taken in the reals.
-/

namespace OMA.S_oeis_a038667

/-- A038667: the least |prod(A) - prod(B)| over the partitions of {1, ..., n} into A and B. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {d : ℕ | ∃ A ⊆ Finset.Icc 1 n,
    d = Int.natAbs ((∏ i ∈ A, (i : ℤ)) - ∏ i ∈ Finset.Icc 1 n \ A, (i : ℤ))}

/-- The largest divisor x of n! with x^2 <= n!. -/
def central (n : ℕ) : ℕ := Nat.findGreatest (fun x => x ∣ n.factorial ∧ x * x ≤ n.factorial) n.factorial

/-- A061057: the difference y - x of the central divisor pair x <= y of n!. -/
def b (n : ℕ) : ℕ := n.factorial / central n - central n

/-- Peterson's conjecture recorded in A038667. -/
theorem main : ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 2 ≤ n ∧
    |(b n : ℝ) / (a n : ℝ) - 1| < ε := by
  sorry

end OMA.S_oeis_a038667
