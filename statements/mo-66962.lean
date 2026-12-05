import Mathlib

/-!
# "Unknot" algebraic set defined by two mutually dependent set of variables

Source: https://mathoverflow.net/questions/66962
Credit: @bry789123-star

For `n ≥ 4` the post lets `V` be the set of all `(a_1, ..., a_n, b_1, ..., b_{n-1})`
in `ℂ^(2n-1)` such that the derivative of `P = ∏ (x - a_k)` is exactly
`n ∏ (x - b_k)`, and says that `V` can be defined by the `n - 1` equalities
`σ_k(b_1, ..., b_{n-1}) = ((n - k)/n) σ_k(a_1, ..., a_n)` for `1 ≤ k ≤ n - 1`,
where `σ_k` is the `k`-th elementary symmetric polynomial. This equivalence is
stated here. The post's question (whether `V` is the image of a rational map)
is not what is stated.
-/

namespace OMA.S_mo_66962

theorem main : ∀ n : ℕ, 4 ≤ n → ∀ (a : Fin n → ℂ) (b : Fin (n - 1) → ℂ),
    (Polynomial.derivative (∏ k : Fin n, (Polynomial.X - Polynomial.C (a k))) =
        Polynomial.C (n : ℂ) * ∏ k : Fin (n - 1), (Polynomial.X - Polynomial.C (b k))) ↔
      ∀ k : ℕ, 1 ≤ k → k ≤ n - 1 →
        ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin (n - 1))), ∏ i ∈ s, b i =
          ((n : ℂ) - (k : ℂ)) / (n : ℂ) *
            ∑ s ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), ∏ i ∈ s, a i := by
  sorry

end OMA.S_mo_66962
