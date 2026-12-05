import Mathlib

/-!
# A036820: Pol's conjecture relating it to the generalized heptagonal numbers

A036820(n) = number of partitions of n with no part congruent to 2 or 3 mod 5.

The entry conjectures (Omar E. Pol) that A036820 is column 1 of triangle A195837,
that 1 together with the row sums of A195837 gives A036820, and that A036820 is
column 3 of the square array A195825.

* A085787 (generalized heptagonal numbers): 0, 1, 4, 7, 13, 18, 27, 34, ...
  For k >= 1 with m = (k+1)/2: m(5m-3)/2 for odd k and m(5m+3)/2 for even k.
* A057077: the period-4 signs 1, 1, -1, -1, ...
* A195827(n,k) = n - A085787(k) when this is >= 0, and A195837 arises from A195827
  as A175003 arises from A195310, i.e. A195837(n,k) = A057077(k-1) * A036820(A195827(n,k)).
  With this definition column 1 is A036820 by construction, so the content of the
  conjecture is the row-sum identity (part 1 below).
* Column 3 of A195825 is the sequence T with T(0) = 1 and, for n >= 1,
  T(n) = sum over k >= 1 with A085787(k) <= n of A057077(k-1) * T(n - A085787(k)).
  Part 2 below says this sequence is A036820.
-/

namespace OMA.S_oeis_a036820

/-- A036820: partitions of `n` with no part congruent to 2 or 3 modulo 5. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => ∀ i ∈ p.parts, i % 5 ≠ 2 ∧ i % 5 ≠ 3)).card

/-- A085787: generalized heptagonal numbers (index 0 gives 0). -/
def hept (k : ℕ) : ℕ :=
  if k % 2 = 1 then ((k + 1) / 2) * (5 * ((k + 1) / 2) - 3) / 2
  else (k / 2) * (5 * (k / 2) + 3) / 2

/-- A057077(k-1) for `k ≥ 1`: the signs 1, 1, -1, -1, 1, 1, -1, -1, ... -/
def sgn (k : ℕ) : ℤ := if (k - 1) % 4 < 2 then 1 else -1

/-- Row sum of A195837 at row `n`: terms A057077(k-1) * A036820(n - A085787(k)). -/
def rowSum (n : ℕ) : ℤ :=
  ∑ k ∈ (Finset.Icc 1 n).filter (fun k => hept k ≤ n), sgn k * (a (n - hept k) : ℤ)

theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n : ℤ) = rowSum n) ∧
    (∀ T : ℕ → ℤ, T 0 = 1 →
      (∀ n : ℕ, 1 ≤ n →
        T n = ∑ k ∈ (Finset.Icc 1 n).filter (fun k => hept k ≤ n), sgn k * T (n - hept k)) →
      ∀ n : ℕ, T n = (a n : ℤ)) := by
  sorry

end OMA.S_oeis_a036820
