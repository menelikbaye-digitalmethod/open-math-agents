import Mathlib

/-!
# OEIS A369713: A polynomial bound on the absolute Möbius sum of factorizations

Sources: https://oeis.org/A369713 and https://arxiv.org/abs/2611.18194

A factorization of n is a multiset of factors at least 2 with product n.
The order is refinement by grouping factors, with top element {n} for
n > 1 and the empty multiset for n = 1. Define the Möbius values to the
top by the usual recurrence. The conjecture bounds the sum of their
absolute values by n^c for a single real exponent c.

Mirzavaziri and Yaqubi give corrected values at 16, 36, 64, and 81.
The definition here uses the poset recurrence, which gives 4, 10, 10,
and 4 at those indices.
-/

namespace OMA.S_oeis_a369713

def factorizations (n : ℕ) : Finset (Multiset ℕ) :=
  (((Finset.range (n + 1)).biUnion fun k =>
    ((Finset.Icc 2 n).sym k).image Sym.toMultiset).filter fun f => f.prod = n)

def Refines (x y : Multiset ℕ) : Prop :=
  ∃ blocks : Multiset (Multiset ℕ), blocks.sum = x ∧ blocks.map Multiset.prod = y

open Classical in
def FollowsMoebius (n : ℕ) (mu : Multiset ℕ → ℤ) : Prop :=
  let top : Multiset ℕ := if n = 1 then 0 else {n}
  mu top = 1 ∧ ∀ x ∈ factorizations n, x ≠ top →
    mu x = -∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), mu y

theorem main : ∃ c : ℝ, ∀ n : ℕ, 0 < n → ∃ mu : Multiset ℕ → ℤ,
    FollowsMoebius n mu ∧
      (∑ x ∈ factorizations n, ((mu x).natAbs : ℝ)) ≤ Real.rpow (n : ℝ) c := by
  sorry

end OMA.S_oeis_a369713
