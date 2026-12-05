import OMAStatements.S_oeis_a113576
import Mathlib

/-! # Reduction oeis-a113576.R1 - odd-digit palindromic primes `≡ 1 mod (2n-1)`, table vs tail

The conjecture: for every `n ≥ 1` there is a `(2n-1)`-digit palindromic prime
`p` with `2n-1 ∣ p-1`. Split at `n = 100`:

* `H1` : `1 ≤ n ≤ 100`, discharged by a finite table of prime witnesses
  (each `n` in this range has a computationally checkable palindromic prime
  witness; primality, the palindrome condition and the congruence of a table
  entry are certifiable).
* `H2` : `n > 100`, the open tail needing a uniform construction. -/

namespace OMA.R_oeis_a113576_R1

/-- Table range: indices `1 ≤ n ≤ 100` are witnessed by a prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 100 → ∃ p : ℕ, OMA.S_oeis_a113576.IsOddPalindromicPrime n p

/-- Tail: every index `n > 100` is witnessed by a prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → ∃ p : ℕ, OMA.S_oeis_a113576.IsOddPalindromicPrime n p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a113576.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega)

end OMA.R_oeis_a113576_R1
