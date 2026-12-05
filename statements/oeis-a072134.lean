import Mathlib

/-!
# A072134: three conjectured identities
Source: https://oeis.org/A072134
Credit: @rgoldman73-dev

The sequence uses the source's earlier, non-conjectural description as the
increasing union of {3,6}, the sequence v(0)=5, v(k+1)=3v(k)+2, and v(k)+2.
It begins 3,5,6,7; thereafter the two increasing sequences interleave.
This description predates Barker's three September 2017 conjectures in the
OEIS revision history. We rely on that published description, rather than
formalizing the separate greedy subset-sum construction in the title.

All three later identities are stated together, with the source's offset 0
and bounds n>2 and n>5. The exponent (n-1)/2 in the real closed form uses
real division and real exponentiation. The generating-function identity
is written as a product; its denominator has constant coefficient 1.
-/

namespace OMA.S_oeis_a072134

def v : ℕ → ℤ
  | 0 => 5
  | k+1 => 3*v k+2

def a (n : ℕ) : ℤ :=
  if n=0 then 3 else if n=1 then 5 else if n=2 then 6 else
    v (n/2-1) + if n%2=0 then 0 else 2

open PowerSeries in
theorem main :
    ((1+X)*(1-3*X^2)*mk a =
      (3+8*X+2*X^2-11*X^3-9*X^4-3*X^5 : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 2<n →
      (a n : ℝ) = -(-1:ℝ)^n + (3:ℝ)^(((n:ℝ)-1)/2) *
        (1-(-1:ℝ)^n+Real.sqrt 3+(-1:ℝ)^n*Real.sqrt 3)) ∧
    (∀ n : ℕ, 5<n → a n = -a (n-1)+3*a (n-2)+3*a (n-3)) := by
  sorry

end OMA.S_oeis_a072134
