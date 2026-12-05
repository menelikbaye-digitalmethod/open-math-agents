import Mathlib

/-!
# On covers of groups by cosets

Source: https://mathoverflow.net/questions/325358
Credit: @JeremyDevs

Question (MathOverflow 325358, Zhi-Wei Sun, 2019). Let `𝒜 = {a_s G_s}_{s=1}^k` be a cover of a
group `G` by (finitely many) left cosets with `a_t G_t` irredundant (where `1 ≤ t ≤ k`). Does the
inequality `k ≥ 1 + f([G : G_t])` always hold? Here the Mycielski function `f` is defined by
`f(∏ p_i^{α_i}) = ∑ α_i (p_i - 1)`. (This is proved for abelian `G`; the index `[G : G_t]` is
known to be finite.)

`main` states the affirmative answer.

Conventions:
* The cosets are `a s • (H s : Set G)` for `a : Fin k → G` and subgroups `H : Fin k → Subgroup G`;
  a cover means their union is `Set.univ`; `a_t G_t` irredundant means that the other cosets
  do not cover `G`.
* `[G : G_t]` is `(H t).index` and `f m = ∑ p ∈ m.primeFactors, m.factorization p * (p - 1)`.
-/

namespace OMA.S_mo_325358

open Pointwise

/-- The Mycielski function `f(∏ p_i^{α_i}) = ∑ α_i (p_i - 1)`. -/
def mycielski (m : ℕ) : ℕ := ∑ p ∈ m.primeFactors, m.factorization p * (p - 1)

/-- If `k` left cosets cover a group and the coset `a_t G_t` is irredundant, then
`k ≥ 1 + f([G : G_t])`. -/
theorem main : ∀ (G : Type) [Group G] (k : ℕ) (a : Fin k → G) (H : Fin k → Subgroup G)
    (t : Fin k), (⋃ s, a s • (H s : Set G)) = Set.univ →
    (⋃ s ∈ {s : Fin k | s ≠ t}, a s • (H s : Set G)) ≠ Set.univ →
    1 + mycielski (H t).index ≤ k := by
  sorry

end OMA.S_mo_325358
