import Mathlib

/-!
# OEIS A229082: circular permutations with `i² + j` of the form `(p - 1)/2`

Source: https://oeis.org/A229082
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of circular permutations `i_0, i_1, …, i_n` of `0, 1, …, n` such that all
the `n + 1` numbers `i_0² + i_1, i_1² + i_2, …, i_{n-1}² + i_n, i_n² + i_0` are of the form
`(p - 1)/2` with `p` an odd prime (offset 1: `1, 1, 1, 0, 2, 3, 7, …`; e.g. `a(2) = 1` due to
`(0, 2, 1)`). The entry states the conjecture (Z.-W. Sun): `a(n) > 0` except for `n = 4`.

Conventions:
* `x` is of the form `(p - 1)/2` with `p` an odd prime iff `2x + 1` is prime.
* A circular arrangement of `0, …, n` is encoded by `σ : Equiv.Perm (Fin (n + 1))`, read as
  `i_k = σ k`, with the successor of position `k` being `k + 1` in `Fin (n + 1)` (wrapping
  around). `a(n) > 0` iff such an arrangement satisfying the condition exists.
-/

namespace OMA.S_oeis_a229082

/-- The conjecture stated in the entry: for every `n ≥ 1` other than `4` there is a circular
arrangement of `0, …, n` with all `2 (i_k² + i_{k+1}) + 1` prime. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 4 → ∃ σ : Equiv.Perm (Fin (n + 1)),
    ∀ k : Fin (n + 1), (2 * ((σ k : ℕ) ^ 2 + (σ (k + 1) : ℕ)) + 1).Prime := by
  sorry

end OMA.S_oeis_a229082
