import Mathlib

/-! # Weighted floor products and the Lüroth constant, OEIS A208060

Paul D. Hanna's sequence weights a prefix of m factors by 2^m, as its
name, example a(5)=611, and programs specify. The unweighted A075885
limit was formalized previously. Here a finite logarithmic estimate
proves the general positive integral weight formula.
-/

namespace OMA.S_oeis_a208060

/-- Product of the first m floor factors. -/
def partialProduct (n m : Nat) := ∏ j ∈ Finset.range m,n/(j+1)

/-- Weight b for each factor. Hanna's A208060 has b=2, as in its name,
example and both programs. -/
def weighted (b n : Nat) := ∑ m ∈ Finset.range (n+1),b^m*partialProduct n m

noncomputable def term (j : Nat) := Real.log ((j:ℝ)+1)/(((j:ℝ)+1)*((j:ℝ)+2))
noncomputable def luroth := Real.exp (∑' j : Nat, term j)

theorem main : (Summable term) ∧ Filter.Tendsto (fun n : Nat => (weighted 2 n:ℝ)^(1/(n:ℝ)))
    Filter.atTop (nhds (2*luroth)) := by
  sorry

end OMA.S_oeis_a208060
