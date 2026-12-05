import Mathlib

/-! # A268150: double binomial absolute sixth moment
Source: https://oeis.org/A268150
Credit: @jaredwilder
The two indices i,j run from 0 to 2n, so k=i-n and l=j-n
are exactly the signed indices -n through n in the original double sum.
All arithmetic in the absolute powers is rational. The recurrence starts
at n=2, where the three indices are nonnegative.
Brent et al. (arXiv:1411.1477v2) give a closed form for the sum; the
recurrence was conjectured separately by R. J. Mathar (Feb 27, 2023).
No novelty is claimed for the published closed form.
-/
namespace OMA.S_oeis_a268150
open Finset
def a (n : ℕ) : ℚ :=
  ∑ i ∈ range (2*n+1), ∑ j ∈ range (2*n+1),
    ((2*n).choose i:ℚ)*((2*n).choose j:ℚ) *
    |((i:ℚ)-n)^2-((j:ℚ)-n)^2|^3
theorem main : ∀ n : ℕ, 2≤n →
  -(4621*(n:ℚ)-8921)*((n:ℚ)-1)^2*a n
  +4*(148256*(n:ℚ)^3-1055204*(n:ℚ)^2+2794799*(n:ℚ)-2529792)*a (n-1)
  -64*(32443*(n:ℚ)-32400)*(2*(n:ℚ)-3)*(2*(n:ℚ)-5)*a (n-2)=0 := by
  sorry
end OMA.S_oeis_a268150
