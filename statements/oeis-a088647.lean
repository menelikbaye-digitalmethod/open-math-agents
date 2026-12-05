import Mathlib

/-!
# OEIS A088647: Finiteness of a prime concatenation sequence

Sources: https://oeis.org/A088647 and https://oeis.org/A075611

A088647 lists a seed of 1 twice, at indices 0 and 1. The subsequent terms
follow the strictly increasing greedy rule given explicitly in its companion
A075611: choose the least integer larger than the last term whose decimal
concatenation after every earlier term is prime. The repeated seed imposes
the same primality condition twice. The conjecture is that the rule stops.
-/

namespace OMA.S_oeis_a088647

def concatenate (x y : ℕ) : ℕ :=
  x * 10 ^ (Nat.digits 10 y).length + y

def FollowsRule (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 1 ∧ ∀ n, IsLeast
    {m : ℕ | a (n + 1) < m ∧ ∀ i < n + 2, (concatenate (a i) m).Prime}
    (a (n + 2))

theorem main : ¬ ∃ a : ℕ → ℕ, FollowsRule a := by
  sorry

end OMA.S_oeis_a088647
