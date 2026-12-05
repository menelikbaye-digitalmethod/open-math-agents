import Mathlib

open MeasureTheory

namespace OMA.S_mo_512617

abbrev Sample (k : ℕ) := Fin k → ℝ

def subsetSum {k : ℕ} (x : Sample k) (s : Finset (Fin k)) : ℝ :=
  ∑ i ∈ s, x i

/-- Count each disjoint pair once, in order of increasing sum.
The inputs with tied sums have probability zero under the sampling law. -/
noncomputable def adjacentDisjointCount (k j : ℕ) (x : Sample k) : ℕ := by
  classical
  exact
    let subsets := (Finset.univ : Finset (Fin k)).powersetCard j
    ((subsets.product subsets).filter fun st =>
      Disjoint st.1 st.2 ∧ subsetSum x st.1 < subsetSum x st.2 ∧
      ¬ ∃ u ∈ subsets, subsetSum x st.1 < subsetSum x u ∧
        subsetSum x u < subsetSum x st.2).card

/-- Lebesgue measure restricted to the unit cube is the product uniform law. -/
noncomputable def expectedCount (k j : ℕ) : ℝ :=
  ∫ x in Set.Icc (0 : Sample k) 1, (adjacentDisjointCount k j x : ℝ)

noncomputable def betaStar : ℝ := (5 - Real.sqrt 5) / 10

/-- MathOverflow 512617. Is the expected count bounded below by a positive
constant times the random-ordering prediction, uniformly in a neighborhood
of the stated proportional subset size? -/
theorem main :
    ∃ c epsilon : ℝ, 0 < c ∧ 0 < epsilon ∧
      ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
        ∀ beta : ℝ, |beta - betaStar| < epsilon →
          let j := ⌊beta * (k : ℝ)⌋₊
          c * ((k - j).choose j : ℝ) ≤ expectedCount k j := by
  sorry

end OMA.S_mo_512617
