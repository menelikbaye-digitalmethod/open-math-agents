import Mathlib

/-!
# The proposed denominator for the mean length of a random cycle

Source: https://oeis.org/A232248. Geoffrey Critzer's experiment selects a
uniform permutation and then one of its cycles uniformly. The proposed
formula is due to Michel Marcus (2019).
-/
namespace OMA.S_oeis_a232248
open Finset

/-- Given j cycles, their mean length is n/j. The unsigned Stirling number
counts permutations with j cycles. This is Heinz's exact expectation formula
in A232248, after canceling n from n!. -/
def expected (n : ℕ) : ℚ :=
  (∑ j ∈ range n, (n.stirlingFirst (j+1) : ℚ) / (j+1)) / (n-1).factorial

/-- Positive Cauchy number of the second kind. This sum is the integral
from zero to one of x(x+1)⋯(x+k-1), using its unsigned Stirling coefficients.
Its reduced numerator is A002657. -/
def cauchy (k : ℕ) : ℚ :=
  ∑ j ∈ range (k+1), (k.stirlingFirst j : ℚ) / (j+1)

/-- The Hirzebruch number A091137(k). -/
def hirzebruch (k : ℕ) : ℕ :=
  ∏ p ∈ (range (k+2)).filter Nat.Prime, p^(k/(p-1))

def proposed (n : ℕ) : ℚ :=
  ∑ k ∈ range (n+1), ((cauchy k).num : ℚ) / hirzebruch k

theorem main : ∀ n : ℕ, 0 < n → (expected n).den = (proposed n).den := by
  sorry

end OMA.S_oeis_a232248
