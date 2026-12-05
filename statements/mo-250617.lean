import Mathlib

/-!
# Polya-type identity for the number of cycles of permutations, small `k`

The question states that a specialization of Polya's enumeration theorem gives
`(1/k!) * sum_{pi in S_k} n^(cyc pi) = C(n+k-1, k)`, where `cyc pi` is the number of cycles of `pi`.

This file formalizes that stated identity, multiplied out to avoid division, for the finite range
`1 <= k <= 5` and all natural numbers `n`. It does not address the closed-form question about the
three-factor sum with the cyclic permutation `xi`.

Source: https://mathoverflow.net/questions/250617
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

Formalization notes:
* `cyc pi` counts all cycles including fixed points: the nontrivial cycles
  (`Equiv.Perm.cycleType`) plus the fixed points.
* Control: for `k = 2`, `cyc` is `2` on the identity and `1` on the swap, so the sum is `n^2 + n`,
  and `2! * C(n+1, 2) = n (n+1)`.
-/

namespace OMA.S_mo_250617

/-- Number of cycles of a permutation, counting fixed points as cycles of length one. -/
def cyc {k : ℕ} (π : Equiv.Perm (Fin k)) : ℕ :=
  Multiset.card π.cycleType + (Finset.univ.filter fun x => π x = x).card

theorem main : ∀ k : ℕ, 1 ≤ k → k ≤ 5 → ∀ n : ℕ,
    ∑ π : Equiv.Perm (Fin k), n ^ cyc π = k.factorial * Nat.choose (n + k - 1) k := by
  sorry

end OMA.S_mo_250617
