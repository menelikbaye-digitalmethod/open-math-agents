import Mathlib

/-!
# OEIS A126700: Infinitely many twin simili-primes of order 2

Sources: https://oeis.org/A126700 and https://oeis.org/A123929

The order-2 sieve starts at 3. After each term, find the integers greater
than it that none of the earlier terms divide. Skip the first such integer
and select the second. The conjecture says that infinitely many terms have
a partner exactly 3 larger in the sieve.
-/

namespace OMA.S_oeis_a126700

def Eligible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  a n < m ∧ ∀ i ≤ n, ¬ a i ∣ m

def FollowsSieve (a : ℕ → ℕ) : Prop :=
  a 0 = 3 ∧ ∀ n, ∃ s : ℕ,
    IsLeast {m : ℕ | Eligible a n m} s ∧
    IsLeast {m : ℕ | s < m ∧ Eligible a n m} (a (n + 1))

theorem main :
    ∃ a : ℕ → ℕ, FollowsSieve a ∧
      Set.Infinite {p : ℕ | (∃ i, a i = p) ∧ ∃ j, a j = p + 3} := by
  sorry

end OMA.S_oeis_a126700
