import Mathlib

/-!
# Residue-class sums of binomial coefficients are never all equal

Source: https://arxiv.org/abs/2410.20498, Proposition 3 (Noga Alon, Maria Axenovich and
John Goldwasser, "On hypercube statistics")

For integers 0 ≤ a < k with 2 < k ≤ d, let q(a, k, d) be the sum of the binomial coefficients
C(d, i) over all 0 ≤ i ≤ d with i ≡ a (mod k). Then for fixed d and k the k numbers
q(a, k, d), 0 ≤ a < k, are not all equal.
-/

namespace OMA.S_arxiv_2410_20498

theorem main : ∀ k d : ℕ, 2 < k → k ≤ d →
    ¬ ∀ a < k, ∀ b < k,
      (∑ i ∈ (Finset.range (d + 1)).filter (fun i => i % k = a), d.choose i) =
        (∑ i ∈ (Finset.range (d + 1)).filter (fun i => i % k = b), d.choose i) := by
  sorry

end OMA.S_arxiv_2410_20498
