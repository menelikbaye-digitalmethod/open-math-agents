import Mathlib

/-!
# OEIS A229005: circular permutations with `|i² - j²|` of the form `(p - 1)/2`

Source: https://oeis.org/A229005
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of undirected circular permutations `i_0, i_1, …, i_n` of `0, 1, …, n` such
that all the `n + 1` numbers `|i_0² - i_1²|, |i_1² - i_2²|, …, |i_{n-1}² - i_n²|, |i_n² - i_0²|` are
of the form `(p - 1)/2` with `p` an odd prime (offset 1: `1, 0, 1, 0, 1, 6, 3, 16, …`; e.g.
`a(1) = 1` due to `(0, 1)`). The entry states the conjecture (Z.-W. Sun): `a(n) > 0` except for
`n = 2, 4`.

Conventions:
* `x` is of the form `(p - 1)/2` with `p` an odd prime iff `2x + 1` is prime (then `x ≥ 1` and
  `p = 2x + 1` is odd).
* A circular arrangement of `0, …, n` is encoded by `σ : Equiv.Perm (Fin (n + 1))`, read as
  `i_k = σ k`, with the successor of position `k` being `k + 1` in `Fin (n + 1)` (wrapping
  around). `a(n) > 0` iff such an arrangement satisfying the condition exists.
-/

namespace OMA.S_oeis_a229005

/-- The conjecture stated in the entry: for every `n ≥ 1` other than `2` and `4` there is a
circular arrangement of `0, …, n` with all `2 |i_k² - i_{k+1}²| + 1` prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 2 → n ≠ 4 → ∃ σ : Equiv.Perm (Fin (n + 1)),
    ∀ k : Fin (n + 1),
      (2 * Int.natAbs (((σ k : ℕ) : ℤ) ^ 2 - ((σ (k + 1) : ℕ) : ℤ) ^ 2) + 1).Prime := by
  sorry

end OMA.S_oeis_a229005
