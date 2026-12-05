import Mathlib

/-!
# A bound of Mandl's type for twin-prime pairs

Source: https://math.stackexchange.com/questions/2347403

Assume the lesser members of the twin-prime pairs have an increasing
enumeration. We use the cutoff in the displayed question, so both
members of a pair must be at most q k for its lesser member to contribute.
In the question's one-based indexing the functions are h(k) = k and
g(k) = k - 2. The enumeration below is indexed from zero.
-/

open scoped BigOperators

namespace OMA.S_mse_2347403

theorem main :
    ∀ q : ℕ → ℕ, StrictMono q →
      (∀ p : ℕ, (p.Prime ∧ (p + 2).Prime) ↔ p ∈ Set.range q) →
      ∃ K : ℕ, ∀ k : ℕ, K < q k →
        (∑ i ∈ (Finset.range k).filter (fun i => q i + 2 ≤ q k), q i) ≤
          (k - 1) * q k := by
  sorry

end OMA.S_mse_2347403
