import OMAReductions.R_oeis_a299537_R1
import Mathlib

/-!
# Step `oeis-a299537.R1.H1`: positivity split by nine two-square slices

Context: OEIS A299537 (Zhi-Wei Sun). The step asks `0 < a n` for every `n > 0` with `4 ∤ n`.
An admissible pair `(x, y)` (`x` or `y` a power of 4, and `x + 3y` a power of 4) gives a
representation as soon as `n² - (x² + y²)` is a sum of two squares `z² + w²`; by the two-square
theorem (`Nat.eq_sq_add_sq_iff`) this is the condition that every prime `q ≡ 3 (mod 4)` divides
`n² - (x² + y²)` to an even power. Nine admissible pairs are used:
`(1,0), (1,1), (4,0), (1,5), (4,4), (13,1), (16,0), (4,20), (16,16)`.

* `H1`: if one of the nine residuals satisfies the two-square criterion, then `0 < a n`.
  This is an infinite family: it contains every `n = 2u² + 4^j` (`j ≤ 2`), since
  `n² - 16^j = (2u²)² + (2^(j+1) u)²`.
* `H2`: the remaining `n` (no slice applies) still have `0 < a n`. This is the open remainder;
  it is nonempty (`n = 89, 125, 173, 279, …`), and no finite list of pairs covers all `n`.

`main` is a case split on the slice condition.
-/
-- Credit: @givanse

namespace OMA.R_oeis_a299537_R1_H1_R1

open OMA.S_oeis_a299537

/-- Slice case: some admissible pair from the list leaves a two-square residual. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n →
  (∃ p ∈ ({(1, 0), (1, 1), (4, 0), (1, 5), (4, 4), (13, 1), (16, 0), (4, 20), (16, 16)} :
      Finset (ℕ × ℕ)),
    p.1 ^ 2 + p.2 ^ 2 ≤ n ^ 2 ∧ ∀ q ∈ (n ^ 2 - (p.1 ^ 2 + p.2 ^ 2)).primeFactors, q % 4 = 3 →
      Even (padicValNat q (n ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))) → 0 < a n

/-- Remainder: no pair from the list leaves a two-square residual. -/
def H2 : Prop := ∀ n : ℕ, 0 < n → ¬ 4 ∣ n →
  ¬ (∃ p ∈ ({(1, 0), (1, 1), (4, 0), (1, 5), (4, 4), (13, 1), (16, 0), (4, 20), (16, 16)} :
      Finset (ℕ × ℕ)),
    p.1 ^ 2 + p.2 ^ 2 ≤ n ^ 2 ∧ ∀ q ∈ (n ^ 2 - (p.1 ^ 2 + p.2 ^ 2)).primeFactors, q % 4 = 3 →
      Even (padicValNat q (n ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))) → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a299537_R1.H1 := by
  intro h1 h2 n hn h4
  by_cases h : ∃ p ∈ ({(1, 0), (1, 1), (4, 0), (1, 5), (4, 4), (13, 1), (16, 0), (4, 20),
      (16, 16)} : Finset (ℕ × ℕ)),
    p.1 ^ 2 + p.2 ^ 2 ≤ n ^ 2 ∧ ∀ q ∈ (n ^ 2 - (p.1 ^ 2 + p.2 ^ 2)).primeFactors, q % 4 = 3 →
      Even (padicValNat q (n ^ 2 - (p.1 ^ 2 + p.2 ^ 2)))
  · exact h1 n hn h4 h
  · exact h2 n hn h4 h

end OMA.R_oeis_a299537_R1_H1_R1

