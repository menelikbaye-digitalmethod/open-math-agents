import Mathlib

/-!
# OEIS A352189: Primes as the record entry times of a greedy sequence

Source: https://oeis.org/A352189

In A352187 start with 1 and 2. A new term must share a prime
factor with the last term and be coprime to the second-last term.
The coprimality condition is dropped if it would exclude every
otherwise eligible term. Choose the least eligible term.
A352188 records the first occurrence index of each positive integer,
using -1 for an absent integer. The conjecture says the record high
values of A352188 occur exactly at 1 and the primes.
-/

namespace OMA.S_oeis_a352189

def Eligible (a : ℕ → ℕ) (n m : ℕ) : Prop :=
  0 < m ∧ (∀ i < n + 2, a i ≠ m) ∧ 1 < m.gcd (a (n + 1))

def Greedy (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧ ∀ n : ℕ,
    let hasCoprime := ∃ m : ℕ, Eligible a n m ∧ m.Coprime (a n)
    IsLeast {m : ℕ | Eligible a n m ∧ (hasCoprime → m.Coprime (a n))}
      (a (n + 2))

def SetsRecord (a : ℕ → ℕ) (m : ℕ) : Prop :=
  ∃ i : ℕ, a i = m ∧
    ∀ k : ℕ, 0 < k → k < m → ∀ j : ℕ, a j = k → j < i

theorem main : ∃ a : ℕ → ℕ, Greedy a ∧
    ∀ m : ℕ, 0 < m → (SetsRecord a m ↔ m = 1 ∨ m.Prime) := by
  sorry

end OMA.S_oeis_a352189
