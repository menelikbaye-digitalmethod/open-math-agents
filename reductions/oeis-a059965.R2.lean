import OMAStatements.S_oeis_a059965
import Mathlib

/-!
Reduction of A059965: every natural number `n > 5` is a sum of three primes.

The target is split by the parity of `n`.

* `H1` is ternary (weak) Goldbach for odd `n > 5`: every odd number above 5 is a
  sum of three primes. This is Helfgott's theorem (arXiv:1312.7748, Acta Math. 2015),
  a published result that Mathlib does not yet contain.

* `H2` is the same three-prime statement restricted to even `n > 5`. A sum of three
  primes is even only when one of the summands is `2`, so `H2` is equivalent to the
  binary (strong) Goldbach conjecture for the even number `n - 2`; this is the open
  half of the target.

Neither `H1` nor `H2` implies the other: `H1` says nothing about even numbers and
`H2` says nothing about odd ones. `main` dispatches on the parity of `n`.
-/

namespace OMA.R_oeis_a059965_R2

/-- Ternary Goldbach for odd `n > 5` (Helfgott's theorem). -/
def H1 : Prop :=
  ∀ n : ℕ, n % 2 = 1 → 5 < n →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

/-- The even case of the target; equivalently, binary Goldbach for `n - 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, n % 2 = 0 → 5 < n →
    ∃ p q r : ℕ, p.Prime ∧ q.Prime ∧ r.Prime ∧ p + q + r = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a059965.main := by
  intro h1 h2 n hn
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · exact h2 n h hn
  · exact h1 n h hn

end OMA.R_oeis_a059965_R2
