import Mathlib

/-!
# Expected cost of unbalanced matching on the unit interval

Source: https://mathoverflow.net/questions/484411/minimum-weight-maximum-matching-in-the-unit-interval
Credit: @romechenko

We put the smaller sample first. Its points must all be matched to
distinct points of the larger sample. The integral is over the unit cube
with product Lebesgue measure, giving independent uniform sample points.
The binomial ratio is the tail of a maximum of a random walk bridge with
`m` up-steps and `n` down-steps.
-/

namespace OMA.S_mo_484411

open MeasureTheory
open scoped BigOperators

noncomputable def matchingCost {m n : ℕ} (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  sInf (Set.range fun assign : Fin m ↪ Fin n => ∑ i, |x i - y (assign i)|)

noncomputable def expectedCost (m n : ℕ) : ℝ :=
  ∫ u : Fin (m + n) → ℝ in Set.pi Set.univ (fun _ => Set.Icc (0 : ℝ) 1),
    matchingCost (fun i => u (Fin.castAdd n i)) (fun j => u (Fin.natAdd m j))

noncomputable def bridgeBound (m n : ℕ) : ℝ :=
  2 * ∑ j ∈ Finset.Icc 1 m, ((m + n).choose (m - j) : ℝ) / (m + n).choose m

theorem main :
    ∀ m n : ℕ, m ≤ n →
      (m : ℝ) / (2 * ((n : ℝ) + 1)) ≤ expectedCost m n ∧
      expectedCost m n ≤ min (Real.sqrt ((m : ℝ) / 2)) (bridgeBound m n) ∧
      bridgeBound m n ≤ 2 * (m : ℝ) / ((n - m : ℕ) + 1 : ℝ) := by
  sorry

end OMA.S_mo_484411
