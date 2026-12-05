import Mathlib

/-!
# arXiv 2503.22421: On a property of the polynomials x^n + (1 - x)^n + a^n

Source: https://arxiv.org/abs/2503.22421 (Hayk Karapetyan)
Credit: @marcusbuffett

The paper studies `K_{a,n} = x ^ n + (1 - x) ^ n + a ^ n` for rational `a ≠ 0`. Its Conjecture 1
(a generalization of Fermat's Last Theorem) says that `K_{a,n}` is irreducible over `ℚ` whenever
`a ∉ {0, -1}`; that conjecture is open. This file states Theorem 4.3 of the paper, which proves
the conjecture for `a = 1/2` and `a = -1/2`: in both cases `K_{a,n}` is irreducible over `ℚ`.

Reading choices:
* For `n = 1`, `K_{a,1} = 1 + a` is a constant, so it is not irreducible; the paper's proof treats
  the degree-at-least-one case (leading coefficient `2` for even `n`, `2 n` for odd `n`), so the
  theorem is stated for `n ≥ 2`.
* Irreducibility is `Irreducible` in `Polynomial ℚ`.
-/

namespace OMA.S_arxiv_2503_22421

open Polynomial

/-- The polynomial `K_{a,n} = x ^ n + (1 - x) ^ n + a ^ n` over `ℚ`. -/
noncomputable def K (a : ℚ) (n : ℕ) : ℚ[X] := X ^ n + (1 - X) ^ n + C (a ^ n)

/-- Theorem 4.3 of arXiv 2503.22421: `K_{a,n}` is irreducible for `a = ± 1/2`. -/
theorem main :
    ∀ n : ℕ, 2 ≤ n → Irreducible (K (1 / 2) n) ∧ Irreducible (K (-1 / 2) n) := by
  sorry

end OMA.S_arxiv_2503_22421
