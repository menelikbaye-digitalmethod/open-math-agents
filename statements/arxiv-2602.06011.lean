import Mathlib

/-! # Correlations of independently signed clusters
Source: https://arxiv.org/abs/2602.06011, Section 8.2, paragraph after Proposition 8.3.
Authors: Tomás Alcalde López and Avelio Sepúlveda.
For a finite partition with an independent symmetric sign on each cluster,
the sum of spin products over all sign assignments vanishes when one
cluster meets the chosen vertices an odd number of times, and equals the
number of assignments when all intersections are even. This is the free
boundary cluster-sign calculation, without the random-current coupling.
-/
namespace OMA.S_arxiv_2602_06011

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem main : ∀ {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
    [DecidableEq C] (cluster : V → C) (A : Finset V),
    (∑ spins : C → Bool, ∏ v ∈ A, sign (spins (cluster v))) =
      if ∀ c, Even ((A.filter fun v => cluster v = c).card) then
        (2 : ℤ) ^ Fintype.card C else 0 := by
  sorry

end OMA.S_arxiv_2602_06011