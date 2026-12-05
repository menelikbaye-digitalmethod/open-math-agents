import Mathlib

/-!
# Mathar's recurrence for Barry's diagonal sums

In A188474, Paul Barry defines the generalized Deutsch triangle by a
binomial sum. Its entry on row p+q in column p is given below. We reindex
Barry's summation by i=j−1. Terms with i>q or i>p vanish, the latter
because the factor binom(p+q+1−i,q+1) is zero. The diagonal n consists of
the entries with 2p+q=n. This uses A188474's triangle formula, which in the
diagonal coordinates has q+1=n−2p+1 in one binomial factor. The displayed
double sum in A188476 instead writes n−p+1 there.

Sources: https://oeis.org/A188474 and https://oeis.org/A188476 .
-/

namespace OMA.S_oeis_a188476
open Finset

def cell (p q : ℕ) : ℚ := ∑ i ∈ range (min p q+1),
  ((i+1:ℕ):ℚ)/(p+q+1-i:ℕ) * (Nat.choose (p+q+1-i) (q+1):ℚ) *
    (Nat.choose (p+q+1-i) (p+1):ℚ)*2^i

def a (n : ℕ) : ℚ := ∑ p ∈ range (n/2+1), cell p (n-2*p)

def Statement : Prop := ∀ n : ℕ, 7≤n →
  ((n:ℚ)+3)*a n+(-4*(n:ℚ)-9)*a (n-1)+(n:ℚ)*a (n-2)-3*a (n-3)+
    3*(5*(n:ℚ)+1)*a (n-4)+6*(n:ℚ)*a (n-5)+6*((n:ℚ)-1)*a (n-6)+
    4*(-(n:ℚ)+3)*a (n-7)=0

theorem main : Statement := by sorry

end OMA.S_oeis_a188476
