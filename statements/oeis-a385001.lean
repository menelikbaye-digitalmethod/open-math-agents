import Mathlib

/-!
# OEIS A385001: partitions of n with k designated summands, asymptotics of column sums

Source: https://oeis.org/A385001

Credit: @max-otc

Claim (Kotesovec's conjecture): for fixed k ≥ 1, Sum_{j=1..n} T(j,k) ~ Pi^(2k) n^(2k) / ((2k)! (2k+1)!) as n tends to infinity.
Convention: T(n,k) is read off the g.f. Product_{i>0} (1 + y x^i/(1-x^i)^2). For every part size present with multiplicity m, one of its m copies is designated (m ways). So T(n,k) is the sum, over partitions of n with exactly k distinct part sizes, of the product of the multiplicities.
-/

namespace OMA.S_oeis_a385001

/-- T n k: sum over partitions of n with k distinct part sizes of the product of the multiplicities. -/
def T (n k : ℕ) : ℕ :=
  ∑ p : Nat.Partition n with p.parts.toFinset.card = k,
    ∏ i ∈ p.parts.toFinset, p.parts.count i

theorem main : ∀ k : ℕ, 1 ≤ k →
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ => ((∑ j ∈ Finset.Icc 1 n, T j k : ℕ) : ℝ))
      (fun n : ℕ => Real.pi ^ (2 * k) * (n : ℝ) ^ (2 * k) /
        (((2 * k).factorial : ℝ) * ((2 * k + 1).factorial : ℝ))) := by
  sorry

end OMA.S_oeis_a385001
