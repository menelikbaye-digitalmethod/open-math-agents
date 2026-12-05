import Mathlib

/-!
# The suffix-sum identity for the valuation semigroup

Ian Cavey, *Effective divisors and Newton-Okounkov bodies of Hilbert schemes
of points on toric surfaces*, the identity following Definition 3.2.
https://arxiv.org/abs/2203.02843

For a weakly increasing list of first coordinates, the sum of the positive
contributions before coordinate j equals the largest suffix sum. This
identifies the two lower-bound expressions defining Gamma_r.
-/

namespace OMA.S_arxiv_2203_02843

open Finset

def suffixSum (p : ℕ → ℕ) (r j i : ℕ) : ℤ :=
  ∑ l ∈ Ico i j, ((r : ℤ) - p j + p l)

theorem main :
    ∀ (n r : ℕ) (p : ℕ → ℕ), MonotoneOn p (Set.Iio n) → ∀ j : Fin n,
      (∑ i ∈ (range (j : ℕ)).filter (fun i => (p (j : ℕ) : ℤ) - p i < r),
        ((r : ℤ) - p (j : ℕ) + p i)) =
      (range ((j : ℕ) + 1)).sup' ⟨(j : ℕ), mem_range.mpr (Nat.lt_succ_self _)⟩
        (suffixSum p r j) := by
  sorry

end OMA.S_arxiv_2203_02843
