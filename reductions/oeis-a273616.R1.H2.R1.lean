import OMAReductions.R_oeis_a273616_R1
import Mathlib
/-!
# A273616, step `oeis-a273616.R1.H2`: split at `m = 1000`
* `H1`: `m ≤ 1000` (explicit `x, y, z, w` for each of the five pairs, for `m` and `4m`);
* `H2`: `m > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_oeis_a273616_R1_H2_R1

/-- The finite range. -/
def H1 : Prop :=
  ∀ p ∈ OMA.S_oeis_a273616.pairs, ∀ m : ℕ, m % 8 = 7 → m ≤ 1000 →
    (∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)) ∧
    (∃ x y z w : ℕ, 4 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z))

/-- The remaining range. -/
def H2 : Prop :=
  ∀ p ∈ OMA.S_oeis_a273616.pairs, ∀ m : ℕ, m % 8 = 7 → 1000 < m →
    (∃ x y z w : ℕ, m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z)) ∧
    (∃ x y z w : ℕ, 4 * m = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare ((p.1 * x ^ 2 + p.2 * y ^ 2) * z))

theorem main : H1 → H2 → OMA.R_oeis_a273616_R1.H2 := by
  intro h1 h2 p hp m hm
  by_cases h : m ≤ 1000
  · exact h1 p hp m hm h
  · exact h2 p hp m hm (by omega)

end OMA.R_oeis_a273616_R1_H2_R1
