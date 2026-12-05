import Mathlib

/-!
# The claimed K-distinct-value optimizer property for the Vandermonde objective

Source: https://mathoverflow.net/questions/178711
Credit: @jaredwilder

READING CHOICES:
- The source assumes an integer 1 ≤ K ≤ N. In particular it does not
  exclude K = 1. It uses weak inequalities in the ordering constraints.
- The original objective is the sum, over all K-subsets S of Fin N,
  of the product of squared differences x_j-x_i for i<j in S.
- A configuration is optimal if no other ordered configuration in [0,1]
  has a strictly larger objective. The finitary image counts distinct values.
- The first unresolved step says that the optimal variables can only take
  K different values; this is expressed as a universal statement about
  every optimum. At K=1 the objective is independent of the variables,
  yielding a direct counterexample with N=2.
- This addresses Step 1. It does not assert the independent Step 5
  closed-form Fekete-point identities.
-/

namespace OMA.S_mo_178711

noncomputable section

def value (N K : ℕ) (x : Fin N → ℝ) : ℝ :=
  ∑ S ∈ (Finset.univ : Finset (Fin N)).powersetCard K,
    ∏ i ∈ S, ∏ j ∈ S.filter (fun j => i < j), (x j - x i)^2

def admissible (N : ℕ) (x : Fin N → ℝ) : Prop :=
  Monotone x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ 1

theorem main :
    ∀ (N K : ℕ), 1 ≤ K → K ≤ N →
      ∀ (x : Fin N → ℝ), admissible N x →
        (∀ y : Fin N → ℝ, admissible N y → value N K y ≤ value N K x) →
        ((Finset.univ : Finset (Fin N)).image x).card ≤ K := by
  sorry

end

end OMA.S_mo_178711
