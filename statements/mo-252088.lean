import Mathlib

/-!
# Bifix-free words and the functional equation `f(x) = qx + qx f(x) - f(x^2)`

A word is bifix-free if no proper nonempty initial segment equals a terminal segment.
Let `a_n^{(q)}` be the number of bifix-free words of length `n` over a `q`-letter alphabet,
`f(x) = ∑ a_n x^n` (with `a_0 = 0`). The question states that `f(x) = qx + qx f(x) - f(x^2)`.
Comparing coefficients of `x^n` for `n ≥ 1` this reads `a_1 = q` and, for `n ≥ 2`,
`a_n = q a_{n-1} - a_{n/2}` when `n` is even and `a_n = q a_{n-1}` when `n` is odd.
Formalized here (a finite check of that coefficient form, with `a_n` defined by direct
enumeration of words, not the closed solution or the questions Q1, Q2): for `q = 2` and
`1 ≤ n ≤ 8`, and `q = 3` and `1 ≤ n ≤ 5`.

Source: https://mathoverflow.net/questions/252088

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_252088

/-- Number of bifix-free words of length `n` over `q` letters: no `k` with `0 < k < n`
such that the first `k` letters equal the last `k` letters. -/
def a (q n : ℕ) : ℕ :=
  ((Finset.univ : Finset (Fin n → Fin q)).filter
    (fun w => ∀ k < n, 0 < k → ∃ i j : Fin n,
      i.val < k ∧ j.val = n - k + i.val ∧ w i ≠ w j)).card

theorem main :
    (∀ n, 1 ≤ n → n ≤ 8 →
      a 2 n = (if n = 1 then 2 else 2 * a 2 (n - 1) - (if n % 2 = 0 then a 2 (n / 2) else 0))) ∧
    (∀ n, 1 ≤ n → n ≤ 5 →
      a 3 n = (if n = 1 then 3 else 3 * a 3 (n - 1) - (if n % 2 = 0 then a 3 (n / 2) else 0))) := by
  sorry

end OMA.S_mo_252088
