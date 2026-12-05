import Mathlib

/-!
# A089582: the Gilbreath (Proth) conjecture

Source: https://oeis.org/A089582

Starting with the primes as row zero, each later row consists of the absolute
differences of consecutive entries in the preceding row.  The conjecture of
Proth, commonly called Gilbreath's conjecture, says that the first entry of
every row after row zero is `1`.

The source indexes primes from `1`.  Here sequences are zero-indexed: the prime
sequence is `Nat.nth Nat.Prime`, and its first entry is index `0`.  Thus the
source statement `d_k(1) = 1` for every `k >= 1` is `d k 0 = 1`.
-/

namespace OMA.S_oeis_a089582

/-- One row of the Gilbreath triangle from a sequence. -/
def differences (a : ℕ → ℕ) : ℕ → ℕ :=
  fun n => Int.natAbs ((a (n + 1) : ℤ) - (a n : ℤ))

/-- Entry `n` of row `k` in the Gilbreath triangle of the primes. -/
noncomputable def d : ℕ → ℕ → ℕ
  | 0, n => Nat.nth Nat.Prime n
  | k + 1, n => differences (d k) n

theorem main : ∀ k : ℕ, 1 ≤ k → d k 0 = 1 := by
  sorry

end OMA.S_oeis_a089582
