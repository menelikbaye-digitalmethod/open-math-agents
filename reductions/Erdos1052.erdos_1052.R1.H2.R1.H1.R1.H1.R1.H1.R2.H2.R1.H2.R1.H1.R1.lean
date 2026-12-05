import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1

/-!
Case split of the finite 80-bit support gap with `5 ∈ X` and `7 ∈ X`
(`Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R2.H2.R1.H2.R1.H1`) on the membership of `11` and `13`.

Why this split. The sibling branches (`5 ∈ X, 7 ∉ X` and `5 ∉ X, 7 ∈ X`) are closed by a kernel replay of a
linear-cutoff branch-and-bound with under 60 nodes. The same replay started from `{5, 7}` does not terminate
in any reasonable size: with the weak `2, 3, 5, 7` sieve it passes 1.5 million nodes inside each of the
`11` and `13` branches. A reduction file cannot hold the replay definitions, so the computation has to live
in proof files of the leaves; this file only separates the branches by difficulty.

Measured sizes of the same replay with exact primality and the bound `p ≤ 2^96` (off-line search, no node
inside the forbidden window was met in the finished branches):

* `H4` (`11 ∉ X`, `13 ∉ X`): 171 nodes, depth 10, all primes at most 163. The sibling replay closes it as is,
  from the prefix `{5, 7}` with `minP = 17`.
* `H3` (`11 ∉ X`, `13 ∈ X`): about 1 900 nodes, depth 29.
* `H2` (`11 ∈ X`, `13 ∉ X`): about 13 000 nodes, depth 30.
* `H1` (`11 ∈ X`, `13 ∈ X`): open. Every sub-branch finishes (about 200 000 nodes) except
  `{5, 7, 11, 13, 19, 31} ⊆ X`, which was stopped at 3 million nodes.

`H2` and `H3` need a sieve stronger than `2, 3, 5, 7` (a base-2 Fermat test suffices) and the bound `2^96`
inside the candidate enumeration.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1

open Finset

/-- The `(5, 7)` branch with `11 ∈ X` and `13 ∈ X`. -/
def H1 : Prop := ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96) →
  (∑ p ∈ X, (p + 1).factorization 3) ≤ 4 →
  (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) →
  23 ∉ X → 137 ∉ X → 547 ∉ X → 5 ∈ X → 7 ∈ X → 11 ∈ X → 13 ∈ X →
  (128 : ℚ) * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 243 →
  (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243

/-- The `(5, 7)` branch with `11 ∈ X` and `13 ∉ X`. -/
def H2 : Prop := ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96) →
  (∑ p ∈ X, (p + 1).factorization 3) ≤ 4 →
  (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) →
  23 ∉ X → 137 ∉ X → 547 ∉ X → 5 ∈ X → 7 ∈ X → 11 ∈ X → 13 ∉ X →
  (128 : ℚ) * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 243 →
  (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243

/-- The `(5, 7)` branch with `11 ∉ X` and `13 ∈ X`. -/
def H3 : Prop := ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96) →
  (∑ p ∈ X, (p + 1).factorization 3) ≤ 4 →
  (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) →
  23 ∉ X → 137 ∉ X → 547 ∉ X → 5 ∈ X → 7 ∈ X → 11 ∉ X → 13 ∈ X →
  (128 : ℚ) * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 243 →
  (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243

/-- The `(5, 7)` branch with `11 ∉ X` and `13 ∉ X`. -/
def H4 : Prop := ∀ X : Finset ℕ, (∀ p ∈ X, p.Prime ∧ 3 < p ∧ p ≤ 2 ^ 96) →
  (∑ p ∈ X, (p + 1).factorization 3) ≤ 4 →
  (∀ r, 3 < r → (∑ p ∈ X, (p + 1).factorization r) ≤ if r ∈ X then 1 else 0) →
  23 ∉ X → 137 ∉ X → 547 ∉ X → 5 ∈ X → 7 ∈ X → 11 ∉ X → 13 ∉ X →
  (128 : ℚ) * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 243 →
  (2 ^ 80 + 1 : ℚ) * 128 * (∏ p ∈ X, ((p : ℚ) + 1) / p) < 2 ^ 80 * 243

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 X hX h3b hlab h23 h137 h547 h5 h7 hlt
  by_cases h11 : 11 ∈ X
  · by_cases h13 : 13 ∈ X
    · exact h1 X hX h3b hlab h23 h137 h547 h5 h7 h11 h13 hlt
    · exact h2 X hX h3b hlab h23 h137 h547 h5 h7 h11 h13 hlt
  · by_cases h13 : 13 ∈ X
    · exact h3 X hX h3b hlab h23 h137 h547 h5 h7 h11 h13 hlt
    · exact h4 X hX h3b hlab h23 h137 h547 h5 h7 h11 h13 hlt

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R2_H2_R1_H2_R1_H1_R1
