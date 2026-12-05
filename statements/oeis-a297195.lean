import Mathlib

namespace OMA.S_oeis_a297195

/-- Bényi–Hajnal's Stirling formula for the row-summed bitriangular-permutation
array, including the exceptional empty row. For i>0 the terms p=0 or q=0 vanish. -/
def a (i : ℕ) : ℕ :=
  if i=0 then 1 else
    ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal i, ∑ j ∈ Finset.range i,
      (j+1).factorial^2*Nat.stirlingSecond pq.1 (j+1)*Nat.stirlingSecond pq.2 (j+1)

/-- The inner binomial sum in Somos's comment, indexed by j=m-1. -/
noncomputable def c (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico 1 (n-1), ((Nat.choose (n-1) j:ℝ)⁻¹)^2

/-- Every coefficient through order K is retained, with a remainder of order
n^(-K-1). The coefficients at orders zero and one are excluded in the conjecture. -/
theorem main : ∀ K : ℕ, ∃ C : ℝ, ∃ N : ℕ, ∀ n ≥ N,
    |c n - 2 * ∑ i ∈ Finset.Ico 2 (K+1), (a i:ℝ) / (n:ℝ)^i| * (n:ℝ)^(K+1) ≤ C := by
  sorry

end OMA.S_oeis_a297195
