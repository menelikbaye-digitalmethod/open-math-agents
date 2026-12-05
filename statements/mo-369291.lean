import Mathlib

/-!
# Multiproduct estimates for an operator on a finite Euclidean space

Source: https://mathoverflow.net/questions/369291

The product contains the first m+2 iterates, starting with the input
vector at iterate zero. Cauchy–Schwarz on the first two factors gives a
bound independent of the number of coordinates. The operator norm bound
suffices, so the estimate also applies to the symmetric operators in the question.
-/

open scoped BigOperators

namespace OMA.S_mo_369291

theorem main :
    ∀ (X : Type) [Fintype X],
      ∀ (A : EuclideanSpace ℝ X →L[ℝ] EuclideanSpace ℝ X) (ε : ℝ),
        0 ≤ ε → ‖A‖ ≤ ε → ∀ f : EuclideanSpace ℝ X, ‖f‖ = 1 →
          ∀ m : ℕ,
            |(∑ x, ∏ i ∈ Finset.range (m + 2), (A ^ i) f x)| ≤
              ε ^ ((m + 2) * (m + 1) / 2) := by
  sorry

end OMA.S_mo_369291
