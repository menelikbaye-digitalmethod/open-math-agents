import Mathlib

/-!
# Permutations with two maximal increasing strings of consecutive values

Sources: https://oeis.org/A001278 and its parent triangle https://oeis.org/A136123.

A bond joins adjacent entries whose values are i and i+1 in that order.
Exactly two nonempty runs of bonds are required. If r blocks remain
after gluing the n-r selected bonds, there are two ordered positive run
lengths summing to n-r, indexed by r<j<n. Their locations among the
r ordered blocks can be chosen in binomial(r,2) ways. Equivalently,
among the n-1 potential bonds fix two runs of those lengths with at
least one unselected edge between them.

The r blocks can be permuted, avoiding all r-1 remaining potential
successor bonds. With b specified bonds forbidden, inclusion-exclusion
subtracts the count after one more gluing from the count omitting this
restriction. The zero-restriction count is r!. Summing gives the nested
count below. It is zero below the OEIS offset of four. The stated
polynomial-coefficient recurrence covers every n with nonnegative lags,
including every case with all arguments at or above the OEIS offset.
-/

namespace OMA.S_oeis_a001278

def avoid : ℕ → ℕ → ℤ
  | r,0 => r.factorial
  | r,b+1 => avoid r b - avoid (r-1) b

def f (r : ℕ) : ℤ := (r.choose 2 : ℤ)*avoid r (r-1)

def pre (j : ℕ) : ℤ := ∑ r ∈ Finset.range j, f r
def a (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, pre j

theorem main : ∀ n : ℕ, 6≤n →
    a n + (-(n:ℤ)-3)*a (n-1) + 3*((n:ℤ)-2)*a (n-2) +
    2*((n:ℤ)-1)*a (n-3) + (-6*(n:ℤ)+17)*a (n-4) +
    (-(n:ℤ)+5)*a (n-5) + 3*((n:ℤ)-4)*a (n-6) = 0 := by
  sorry

end OMA.S_oeis_a001278
