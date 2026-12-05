import Mathlib

/-!
# Finding a pair related by a small multiplier modulo a prime

Source: https://mathoverflow.net/questions/260350

For any r with 2 raised to r at most k, a sufficient threshold t is
one plus the integer quotient of p minus one by r plus one. One may
take the largest such r. For k equal to one the threshold exceeds the
number of available nonzero residues, as required.
-/

namespace OMA.S_mo_260350

theorem main :
    ∀ (p k r : ℕ), p.Prime → 1 ≤ k → k < p → 2 ^ r ≤ k →
      ∀ S : Finset (ZMod p), 0 ∉ S → (p - 1) / (r + 1) < S.card →
        ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧
          ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ y = (j : ZMod p) * x := by
  sorry

end OMA.S_mo_260350
