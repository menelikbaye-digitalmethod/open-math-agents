import OMAStatements.S_opg_sets_with_distinct_subset_sums
import Mathlib
/-!
# Reduction opg-sets-with-distinct-subset-sums.R2: split off sets of powers of two
A set of distinct powers of two inside `[1, n]` has at most `⌊log₂ n⌋ + 1` elements, so the bound
holds there with `c = 1`. The constant for the whole statement is the larger of the two.
* `H1`: sets consisting of powers of two;
* `H2`: sets with an element that is not a power of two (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_opg_sets_with_distinct_subset_sums_R2
open OMA.S_opg_sets_with_distinct_subset_sums

/-- Sets of powers of two. -/
def H1 : Prop := ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S → (∀ x ∈ S, ∃ i : ℕ, x = 2 ^ i) →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

/-- Sets with an element that is not a power of two (the open core). -/
def H2 : Prop := ∃ c : ℝ, ∀ (n : ℕ) (S : Finset ℕ),
    S ⊆ Finset.Icc 1 n → HasDistinctSubsetSums S → (¬ ∀ x ∈ S, ∃ i : ℕ, x = 2 ^ i) →
      (S.card : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 + c

theorem main : H1 → H2 → type_of% @OMA.S_opg_sets_with_distinct_subset_sums.main := by
  rintro ⟨c1, h1⟩ ⟨c2, h2⟩
  refine ⟨max c1 c2, fun n S hS hD => ?_⟩
  by_cases hp : ∀ x ∈ S, ∃ i : ℕ, x = 2 ^ i
  · exact (h1 n S hS hD hp).trans (by linarith [le_max_left c1 c2])
  · exact (h2 n S hS hD hp).trans (by linarith [le_max_right c1 c2])

end OMA.R_opg_sets_with_distinct_subset_sums_R2
