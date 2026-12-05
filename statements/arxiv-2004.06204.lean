import Mathlib

/-!
# Parity of the number of partitions with odd multiplicities

Source: https://arxiv.org/abs/2004.06204
Credit: @max-otc

Let a(n) be the number of partitions of n in which every part appears with odd multiplicity.
Conjecture: a(8m+7) is odd for asymptotically 50% of m, read as natural density 1/2:
the proportion of m < N with a(8m+7) odd tends to 1/2 as N → ∞.
Conventions: m ranges over ℕ starting at 0, and the density is taken over m in range N.
Not stated here: the paper's explicit parity characterizations for n not congruent to 7 mod 8.
-/

namespace OMA.S_arxiv_2004_06204

/-- a(n): number of partitions of n in which each part that occurs has odd multiplicity. -/
def a (n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Nat.Partition n)).filter
    (fun p => ∀ i ∈ p.parts, Odd (p.parts.count i))).card

theorem main :
    Filter.Tendsto
      (fun N : ℕ =>
        (((Finset.range N).filter (fun m => Odd (a (8 * m + 7)))).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds (1 / 2 : ℝ)) := by
  sorry

end OMA.S_arxiv_2004_06204
