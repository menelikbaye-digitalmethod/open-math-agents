import Mathlib

/-!
# OEIS A229141: circular permutations with `i² + j` a quadratic residue mod `2n + 1`

Source: https://oeis.org/A229141
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n)` is the number of circular permutations `i_1, …, i_n` of `1, …, n` such that all the `n`
sums `i_1² + i_2, …, i_{n-1}² + i_n, i_n² + i_1` are among those integers `m` with the Jacobi
symbol `(m / (2n + 1))` equal to `1` (offset 1: `1, 0, 0, 2, 0, 1, 0, 5, 35, …`; e.g. `a(6) = 1`
due to `(1, 3, 5, 2, 6, 4)`). The entry states the conjecture (Z.-W. Sun): `a(n) > 0` if
`2n + 1` is a prime greater than `11`.

Conventions:
* The circular arrangement is `σ : Equiv.Perm (Fin n)`, read as `i_{k+1} = σ k + 1` for
  `k : Fin n`; the successor of position `k` is `(k + 1) mod n`.
* The Jacobi symbol is Mathlib's `jacobiSym`. `a(n) > 0` iff such an arrangement exists.
-/

namespace OMA.S_oeis_a229141

/-- The value `i_{k+1} = σ k + 1` of the arrangement of `1, …, n` encoded by `σ`. -/
def val {n : ℕ} (σ : Equiv.Perm (Fin n)) (k : Fin n) : ℕ :=
  (σ k : ℕ) + 1

/-- The conjecture stated in the entry: if `2n + 1` is a prime `> 11`, there is a circular
arrangement of `1, …, n` with all Jacobi symbols `((i_k² + i_{k+1}) / (2n + 1))` equal to `1`. -/
theorem main : ∀ n : ℕ, (2 * n + 1).Prime → ∀ hn : 11 < 2 * n + 1, ∃ σ : Equiv.Perm (Fin n),
    ∀ k : Fin n, jacobiSym ((val σ k : ℤ) ^ 2 + val σ ⟨(k + 1) % n, Nat.mod_lt _ (by omega)⟩)
      (2 * n + 1) = 1 := by
  sorry

end OMA.S_oeis_a229141
