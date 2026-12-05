import Mathlib

/-!
# OEIS A229130: permutations with `i² + j` coprime to `n - 1` and `n + 1`

Source: https://oeis.org/A229130
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of permutations `i_0, i_1, …, i_n` of `0, 1, …, n` with `i_0 = 0` and
`i_n = n` such that the `n + 1` numbers `i_0² + i_1, i_1² + i_2, …, i_{n-1}² + i_n, i_n² + i_0` are
all relatively prime to both `n - 1` and `n + 1` (offset 1: `1, 0, 1, 1, 0, 6, 3, 42, …`; e.g.
`a(4) = 1` due to `(0, 1, 3, 2, 4)`). The entry states the conjecture (Z.-W. Sun): `a(n) > 0`
except for `n = 2, 5, 11`.

Conventions:
* The permutation is `σ : Equiv.Perm (Fin (n + 1))`, read as `i_k = σ k`; the conditions
  `i_0 = 0`, `i_n = n` are `σ 0 = 0`, `σ (Fin.last n) = Fin.last n`, and the `n + 1` numbers are
  `i_k² + i_{k+1}` with `k + 1` taken in `Fin (n + 1)` (so the last one is `i_n² + i_0`).
* Relatively prime is `Nat.Coprime` (for `n = 1`, coprime to `n - 1 = 0` means equal to `1`).
* `a(n) > 0` iff such a permutation exists.
-/

namespace OMA.S_oeis_a229130

/-- The conjecture stated in the entry: for every `n ≥ 1` other than `2, 5, 11` there is such a
permutation. -/
theorem main : ∀ n : ℕ, 1 ≤ n → n ≠ 2 → n ≠ 5 → n ≠ 11 → ∃ σ : Equiv.Perm (Fin (n + 1)),
    σ 0 = 0 ∧ σ (Fin.last n) = Fin.last n ∧ ∀ k : Fin (n + 1),
      Nat.Coprime ((σ k : ℕ) ^ 2 + (σ (k + 1) : ℕ)) (n - 1) ∧
        Nat.Coprime ((σ k : ℕ) ^ 2 + (σ (k + 1) : ℕ)) (n + 1) := by
  sorry

end OMA.S_oeis_a229130
