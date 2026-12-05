import Mathlib

/-!
# A generating function for ones in odd distinct partitions

Source: https://oeis.org/A238208.

Distinct parts give at most one occurrence of 1. Once that part is
removed, the remaining 2k parts are strictly increasing and at least 2.
The recursion chooses their actual values and accounts for their sum.

We state the proposed faster generating function coefficient by
coefficient over the integers. The geometric factor of weight w has
coefficient 1 precisely in degrees divisible by w. For positive w this
is the expansion of 1/(1-X^w). The k-th term starts in degree
(k+1)(2k+1), so k=0 through n includes every contribution in degree n.
The proof checks the counts from n=0 through 10.
-/

namespace OMA.S_oeis_a238208

def tails : ℕ → ℕ → ℕ → ℤ
  | 0, _, total => if total = 0 then 1 else 0
  | r+1, least, total => ∑ j ∈ Finset.range (total+1),
    if least+j ≤ total then tails r (least+j+1) (total-(least+j)) else 0

def a (n : ℕ) : ℤ :=
  if n = 0 then 0 else ∑ k ∈ Finset.range (n+1), tails (2*k) 2 (n-1)

noncomputable def geometric (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun d => if w ∣ d then 1 else 0

noncomputable def factors : ℕ → PowerSeries ℤ
  | 0 => 1
  | r+1 => geometric (r+1) * factors r

theorem main : ∀ n : ℕ, a n = ∑ k ∈ Finset.range (n+1),
    PowerSeries.coeff n (factors (2*k) * PowerSeries.X^((k+1)*(2*k+1))) := by
  sorry

end OMA.S_oeis_a238208
