import Mathlib

/-!
# Hirzebruch–Jung expansion with all coefficients equal to two

Boris Tsvelikhovskiy, *The universe inside Hall algebras of coherent sheaves on
toric resolutions*, the continued fraction identity of Example 2.5.
https://arxiv.org/abs/2201.07847

For every integer r at least two, the Hirzebruch–Jung expansion of r/(r−1)
has exactly r−1 entries, all equal to two. The expansion uses the negative
continued fraction convention and the coefficient bound in Remark 2.4.
-/

namespace OMA.S_arxiv_2201_07847

def hjValue : List ℕ → ℚ
  | [] => 0
  | a :: tail => (a : ℚ) - (hjValue tail)⁻¹

theorem main : ∀ (r : ℕ) (_ : 2 ≤ r) (xs : List ℕ),
    (xs ≠ [] ∧ (∀ a ∈ xs, 2 ≤ a) ∧ hjValue xs = (r : ℚ) / ((r : ℚ) - 1)) ↔
      xs = List.replicate (r - 1) 2 := by
  sorry

end OMA.S_arxiv_2201_07847
