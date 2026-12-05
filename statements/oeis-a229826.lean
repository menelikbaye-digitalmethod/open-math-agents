import Mathlib

/-!
# A229826: Evil (A001969) numbers divisible by 7 but not divisible by 3.

Source: https://oeis.org/A229826
Credit: @Squee451

Data: 77, 119, 154, 175, 238, 245, 287, 308, 329, 343, 350, 371, 413, 427, 455, 469, 476, ...

Conjecture (Vladimir Shevelev, Sep 30 2013, in the entry's comments): By the Moser-Newman
phenomenon, among the first N positive integers divisible by 3, the evil numbers are always in the
majority. But what happens if we remove from the positive numbers the multiples of 3? We
conjecture that in this case we obtain another phenomenon: among the first N such positive
integers divisible by 7, the odious numbers (A000069) are always in the majority.

Conventions.
* A number is evil (odious) when the number of ones in its binary expansion is even (odd).
* "Such positive integers divisible by 7" are the positive multiples of 7 that are not multiples
  of 3: 7, 14, 28, 35, 49, 56, 70, 77, ... The first N of them are those up to the N-th one, so
  the statement is made for every cutoff `X ≥ 7`: among the positive `k ≤ X` with `7 ∣ k` and
  `¬ 3 ∣ k`, there are strictly more odious numbers than evil ones. (Every nonempty initial
  segment of the list is obtained from some cutoff `X ≥ 7`.)
-/

namespace OMA.S_oeis_a229826

/-- The number of ones in the binary expansion. -/
def binaryWeight (k : ℕ) : ℕ := (Nat.digits 2 k).sum

/-- The positive multiples of 7 up to `X` that are not multiples of 3. -/
def eligible (X : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun k => 7 ∣ k ∧ ¬ 3 ∣ k

theorem main : ∀ X : ℕ, 7 ≤ X →
    ((eligible X).filter fun k => Even (binaryWeight k)).card <
      ((eligible X).filter fun k => Odd (binaryWeight k)).card := by
  sorry

end OMA.S_oeis_a229826
