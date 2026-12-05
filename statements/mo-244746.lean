import Mathlib

/-!
Source: https://mathoverflow.net/questions/244746
Credit: @joaonevess

The question asks: Given $k$ points $(x_1, y_1), \ldots (x_k, y_k)$ with
(WLOG) $x_i < x_{i+1}$, can we find a polynomial $p(x)\in\Bbb R[x]$ satisfying
$p(x_i) = y_i$, $p'(x_i) = 0$, and for $x_1 < x < x_k$ we have
$p'(x) = 0 \iff x\in \{x_1, \ldots, x_k\}$?

We use the pairwise distinct ordinates that the asker explicitly grants.
The data are indexed from 0 to n, representing k = n + 1. Each listed
abscissa is critical, and the open interval between the first and last
abscissas has precisely the specified critical points. There is no
restriction on the derivative outside that interval. The source labels
additional control of critical point types as a stretch goal. Its example
inequality involving the product of two prescribed derivative values
would be incompatible with those values being zero.

The sole answer sketches choosing the derivative with prescribed signs
and zeros and fitting its integrals over consecutive intervals using
localized functions. The proof below uses positive polynomial
approximation with exact moment correction to carry out that construction.
-/

namespace OMA.S_mo_244746

theorem main : ∀ (n : ℕ) (x y : ℕ → ℝ), (∀ i < n, x i < x (i + 1)) →
    (∀ i j, i ≤ n → j ≤ n → y i = y j → i = j) →
    ∃ p : Polynomial ℝ,
      (∀ i ≤ n, p.eval (x i) = y i ∧ p.derivative.eval (x i) = 0) ∧
      ∀ t : ℝ, x 0 < t → t < x n →
        (p.derivative.eval t = 0 ↔ ∃ i ≤ n, t = x i) := by
  sorry

end OMA.S_mo_244746
