import Mathlib

/-!
# MathOverflow 416315: Number-theoretic proof of integrality of a fraction and asymptotics of sum over partitions related to symmetric group

Source: https://mathoverflow.net/questions/416315
Credit: @YevhenDiachenko0

For `α = (α_1, ..., α_n)` with `1 α_1 + ... + n α_n = n` (a cycle type of `S_n`), let
`L_α = min (L : ∀ i, α_i ≠ 0 → i ∣ L)`, the least common multiple of the `i` with `α_i ≠ 0`.
The first question asks for a proof that the fraction
`n! / (1^{α_1} ⋯ n^{α_n} · α_1! ⋯ α_n! · φ(L_α))` is an integer (`φ` is Euler's totient).
This file formalizes exactly that integrality claim, for every `n` and every such `α`:
the denominator divides `n!` in the natural numbers.

Conventions: `α` is a function `ℕ → ℕ` of which only the values `α 1, ..., α n` are used
(sums, products and the lcm range over `Finset.Icc 1 n`); the lcm of the empty set (only
possible for `n = 0`) is `1`. The second question of the post (the asymptotics of the sum of
these fractions over all partitions of `n`) is an open-ended request and is not formalized.
-/

namespace OMA.S_mo_416315

theorem main : ∀ (n : ℕ) (α : ℕ → ℕ), (∑ i ∈ Finset.Icc 1 n, i * α i = n) →
    (Nat.totient ((Finset.filter (fun i => α i ≠ 0) (Finset.Icc 1 n)).lcm id) *
      ∏ i ∈ Finset.Icc 1 n, (i ^ α i * (α i).factorial)) ∣ n.factorial := by
  sorry

end OMA.S_mo_416315
