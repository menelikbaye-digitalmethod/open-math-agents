import Mathlib

/-!
# Optimal exponent in Dirichlet's theorem on diophantine approximation

Source: https://mathoverflow.net/questions/393932
Credit: @xor2k

The question asks whether the following is true (quoted from the post, TeX as in the source):

  Let $\vec x = (x_1,x_2,\dots, x_k) \in \mathbb{R}^k$ and let $\varepsilon > 0$. Suppose that
  for each sufficiently large $N$ there exists
  $(n_0,n_1,n_2,\dots,n_k) \in \mathbb{Z}^{k+1} \setminus \{\vec 0\}$ with
  $\max(|n_1|,|n_2|,\dots,|n_k|) \leq N$ and
  $$ |n_0+ n_1x_1 + n_2 x_2 + \dots + n_k x_k| < N^{-k-\varepsilon}.$$
  Then $1,x_1,x_2,\dots, x_k$ are linearly dependent over $\mathbb{Q}$.

Reading choices:
* The claim is for every dimension `k`, every real vector `x` and every real `ε > 0`, as posed;
  no further hypothesis on `x` is made in the post.
* 'for each sufficiently large N' is `∀ᶠ N in atTop`. Here `N` ranges over the reals. This is the
  weaker of the two readings of the claim (a hypothesis for all large real `N` implies it for
  all large integer `N`), so a refutation of this statement also refutes the reading with
  integer `N`.
* `(n₀, n₁, ..., n_k) ≠ 0` is `n₀ ≠ 0 ∨ n ≠ 0`; the bound uses `N ^ (-k - ε)` (real power).
* 'linearly dependent over Q' is the negation of Mathlib's `LinearIndependent ℚ` for the family
  `1, x₁, ..., x_k` of real numbers (indexed by `Fin (k + 1)`).

Disclosure: in the data dump used here (it ends in April 2024) the question has no answers;
answers posted later were not available.
-/

namespace OMA.S_mo_393932

/-- The conjecture of the question, for all `k`, `x` and `ε > 0`. -/
theorem main :
    ∀ (k : ℕ) (x : Fin k → ℝ) (ε : ℝ), 0 < ε →
      (∀ᶠ N : ℝ in Filter.atTop, ∃ (n₀ : ℤ) (n : Fin k → ℤ), (n₀ ≠ 0 ∨ n ≠ 0) ∧
        (∀ i, |(n i : ℝ)| ≤ N) ∧
        |(n₀ : ℝ) + ∑ i, (n i : ℝ) * x i| < N ^ (-(k : ℝ) - ε)) →
      ¬ LinearIndependent ℚ (Fin.cons (1 : ℝ) x : Fin (k + 1) → ℝ) := by
  sorry

end OMA.S_mo_393932
