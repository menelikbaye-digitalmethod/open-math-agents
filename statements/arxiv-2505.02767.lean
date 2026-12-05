import Mathlib

/-!
# Sum-of-squares identities for Sun's polynomials S_n^(m)(x)

Source: https://arxiv.org/abs/2505.02767, Theorem 1.1(i) and the first identity of
Theorem 1.1(ii) (Zhi-Wei Sun, "A family of polynomials and related congruences and series")

For m, n ∈ ℕ let
  S_n^(m)(x) = ∑_{i,j=0}^{n} C(n,i)^m C(n,j)^m C(i+j,i) x^(i+j) ∈ ℤ[x].
Then, for every n:
* for m ≥ 1,
  S_n^(m)(x) = ∑_{k=0}^{n} C(n,k)^2 x^(2k) (∑_{j=0}^{n-k} C(n,j+k)^(m-1) C(n-k,j) x^j)^2;
* S_n^(0)(x) = ∑_{k=0}^{n} x^(2k) (∑_{j=0}^{n-k} C(j+k,k) x^j)^2;
* S_n^(1)(x) = ∑_{k=0}^{n} C(n,k)^2 x^(2k) (1+x)^(2(n-k)).
-/

namespace OMA.S_arxiv_2505_02767

open Polynomial Finset

theorem main :
    (∀ m n : ℕ, 1 ≤ m →
      (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℤ[X]) ^ m * (n.choose j : ℤ[X]) ^ m * ((i + j).choose i : ℤ[X]) *
            X ^ (i + j))) =
        ∑ k ∈ range (n + 1), (n.choose k : ℤ[X]) ^ 2 * X ^ (2 * k) *
          (∑ j ∈ range (n - k + 1),
            (n.choose (j + k) : ℤ[X]) ^ (m - 1) * ((n - k).choose j : ℤ[X]) * X ^ j) ^ 2) ∧
    (∀ n : ℕ,
      (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℤ[X]) ^ 0 * (n.choose j : ℤ[X]) ^ 0 * ((i + j).choose i : ℤ[X]) *
            X ^ (i + j))) =
        ∑ k ∈ range (n + 1), X ^ (2 * k) *
          (∑ j ∈ range (n - k + 1), ((j + k).choose k : ℤ[X]) * X ^ j) ^ 2) ∧
    (∀ n : ℕ,
      (∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1),
          ((n.choose i : ℤ[X]) ^ 1 * (n.choose j : ℤ[X]) ^ 1 * ((i + j).choose i : ℤ[X]) *
            X ^ (i + j))) =
        ∑ k ∈ range (n + 1), (n.choose k : ℤ[X]) ^ 2 * X ^ (2 * k) * (1 + X) ^ (2 * (n - k))) := by
  sorry

end OMA.S_arxiv_2505_02767
