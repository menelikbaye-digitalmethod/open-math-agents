import Mathlib

/-!
# A060432: Partial sums of A002024

Source: https://oeis.org/A060432
Credit: @jsnider3

Aditya A Gupta and Sean A. Irvine, Apr 26 2026:
Conjecture: a(n) is the minimum diameter of an (n+1)-element set of integers for which
no nonzero d has more than d representations as a difference of elements of the set.
Known to be true for n <= 16.

## Conventions

* Both sequences have offset 1. In A002024 the value k occurs k consecutive
  times, starting after position (k-1)k/2. We sum the first n entries.
* Read d as a positive difference. Reversing an ordered pair gives the same
  number of representations for -d, so this bounds each nonzero difference
  by its magnitude. Each representation of d is determined by its lower endpoint.
* Diameter is the largest absolute difference. The minimum is attained, and
  the conjecture includes the verified cases starting at n = 1.
-/

namespace OMA.S_oeis_a060432

def a (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, ((Nat.sqrt (8 * i + 1) + 1) / 2)

def admissible (S : Finset ℤ) : Prop :=
  ∀ d : ℕ, 0 < d → (S.filter fun x => x + (d : ℤ) ∈ S).card ≤ d

def diameter (S : Finset ℤ) : ℕ :=
  (S ×ˢ S).sup fun xy => (xy.1 - xy.2).natAbs

theorem main : ∀ n : ℕ, 1 ≤ n →
    IsLeast {D : ℕ | ∃ S : Finset ℤ, S.card = n + 1 ∧ admissible S ∧ diameter S = D}
      (a n) := by
  sorry

end OMA.S_oeis_a060432
