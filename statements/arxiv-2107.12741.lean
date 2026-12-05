import Mathlib

/-!
# Partitioning all k-subsets into r-wise intersecting families

Source: https://arxiv.org/abs/2107.12741
Credit: @max-otc

Claim: for r ≥ 2 and k ≤ (r-1)/r * n, the family of all k-subsets of an n-set cannot be
partitioned into fewer than ⌈n - r/(r-1) * (k-1)⌉ r-wise intersecting families.
Conventions: the ground set is Fin n. A partition into m families is a coloring by Fin m
(empty classes are allowed). A family is r-wise intersecting if any r members, repeats allowed,
have a common element. The ceiling bound is stated as: m ≥ n - r/(r-1) * (k-1) in ℚ,
which is equivalent for integer m. The hypothesis k ≤ (r-1)/r * n is written as r*k ≤ (r-1)*n.
-/

namespace OMA.S_arxiv_2107_12741

/-- A coloring `c` of the subsets of `Fin n` by `Fin m` is a partition of the `k`-subsets into
`r`-wise intersecting families: any `r` `k`-subsets of the same color have a common element. -/
def IsGoodColoring (r n k m : ℕ) (c : Finset (Fin n) → Fin m) : Prop :=
  ∀ i : Fin m, ∀ A : Fin r → Finset (Fin n),
    (∀ j, (A j).card = k ∧ c (A j) = i) → ∃ x : Fin n, ∀ j, x ∈ A j

theorem main : ∀ r n k m : ℕ, 2 ≤ r → r * k ≤ (r - 1) * n →
    (∃ c : Finset (Fin n) → Fin m, IsGoodColoring r n k m c) →
    (n : ℚ) - (r : ℚ) / ((r : ℚ) - 1) * ((k : ℚ) - 1) ≤ (m : ℚ) := by
  sorry

end OMA.S_arxiv_2107_12741
