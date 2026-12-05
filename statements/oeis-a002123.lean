import Mathlib

/-!
# OEIS A002123

Source: https://oeis.org/A002123
Credit: @JensFred

The OEIS title prints minus signs before the previous terms, but that sign
conflicts with the supplied values and the Haskell recurrence on the source
page. This statement uses the recurrence from that program:
a(n) + sum_{q odd prime, q < n} a(n-q) is n when n is prime and 0 otherwise.
At n=6 the previous terms sum to 3, so the table gives a(6)=-3.
The minus sign printed in the title would instead give a(6)=3.
The source sequence has offset 1, with a(1)=a(2)=0. To make it a unique
function on all of ℕ, this statement explicitly extends it by a(0)=0.
-/

namespace OMA.S_oeis_a002123

def IsA002123 (a : ℕ → ℤ) : Prop :=
  a 0 = 0 ∧ a 1 = 0 ∧ a 2 = 0 ∧
    ∀ n : ℕ, 2 < n →
      a n +
          (∑ q ∈ (Finset.range n).filter (fun q => Nat.Prime q ∧ 3 ≤ q), a (n - q)) =
        if Nat.Prime n then n else 0

theorem main : ∃! a : ℕ → ℤ, IsA002123 a := by
  sorry

end OMA.S_oeis_a002123
