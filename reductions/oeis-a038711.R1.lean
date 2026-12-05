import OMAStatements.S_oeis_a038711
import Mathlib

/-!
Reduction oeis-a038711.R1: Fortune's conjecture for `P_n + m`, split at `p_{n+1}²`.

Let `P_n = p_1 ⋯ p_n` and let `m ≥ 1` be least with `P_n + m` prime.  A prime factor `q` of `m`
among `p_1, …, p_n` would divide `P_n` and so the prime `P_n + m > q`, which is impossible.  Hence
every prime factor of `m` is at least `p_{n+1}` (in Lean, `Nat.nth Nat.Prime n`), and a composite
`m` satisfies `m ≥ (minFac m)² ≥ p_{n+1}²`.  That classical sieve observation is H1.

H2 is the open core: the least offset is below `p_{n+1}²`, i.e. there is a prime in
`(P_n, P_n + p_{n+1}²)`.
-/

namespace OMA.R_oeis_a038711_R1

open OMA.S_oeis_a038711

/-- The least offset is `1`, a prime, or at least `p_{n+1}²`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → IsLeastPrimeOffset n m → m = 1 ∨ m.Prime ∨ (Nat.nth Nat.Prime n) ^ 2 ≤ m

/-- The least offset is below `p_{n+1}²`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → IsLeastPrimeOffset n m → m < (Nat.nth Nat.Prime n) ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a038711.main := by
  intro h1 h2 n m hn hm
  rcases h1 n m hn hm with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exact absurd (h2 n m hn hm) (not_lt.mpr h)

end OMA.R_oeis_a038711_R1
