import OMAStatements.S_arxiv_2603_17434
import Mathlib

/-!
Reduction arxiv-2603.17434.R1: Vieta jumping turns `A(n)` into values of Chebyshev polynomials.

For `a ∈ A(n)` we have `gcd(a, n) = 1`, so `a n ∣ a² + n² - 1`; write `a² + n² - 1 = k a n`.
Then `k ≥ 2`, and Vieta jumping `(a, n) ↦ (k a - n, a)` descends to `(0, 1)`.  Reading the descent
backwards, `n = S_j(k)` and `a = S_{j-1}(k)` for some `j`, where `S_j` is the rescaled Chebyshev
polynomial of the second kind (`S_0 = 1`, `S_1 = X`, `S_{j+2} = X S_{j+1} - S_j`, so
`S_j(x) = U_j(x/2)`).  Since `j ↦ S_j(k)` is strictly increasing for `k ≥ 2`, the pair `(k, n)`
determines `a`, so `a ↦ k` is injective on `A(n)`.  This classification is H1.

H2 is the open core: an integer `n > 1` is a value `S_j(k)` for at most three integers `k ≥ 2`.
It always is for `k = n` (`j = 1`) and `k = 2` (`j = n - 1`, since `S_j(2) = j + 1`), so H2 says that
`n` has at most one further representation.  Ruling out coincidences `S_{j}(k) = S_{j'}(k')` is an
exponential Diophantine problem (already `j = 3, j' = 6` leads to a genus-two curve).
-/

namespace OMA.R_arxiv_2603_17434_R1

/-- Vieta jumping: `|A(n)|` is at most the number of `k ≥ 2` with `n = S_j(k)` for some `j`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (OMA.S_arxiv_2603_17434.setA n).card ≤
    Set.ncard {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ,
      (Polynomial.Chebyshev.S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)}

/-- At most three `k ≥ 2` have `n` among the values `S_j(k)`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Set.ncard {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ,
      (Polynomial.Chebyshev.S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)} ≤ 3

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2603_17434.main := by
  intro h1 h2 n hn
  exact (h1 n hn).trans (h2 n hn)

end OMA.R_arxiv_2603_17434_R1
