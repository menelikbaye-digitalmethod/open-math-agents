import Mathlib

/-!
# Are there infinitely many permutable primes?

Source: https://mathoverflow.net/questions/514708
Credit: @jarrettbranch

The question: *A permutable prime is a prime number p = a_1 … a_n, where a_i are its digits in base
10, such that for every permutation σ of {1, …, n}, the number q = a_{σ(1)} … a_{σ(n)} is also a
prime number. ... Are there infinitely many permutable primes?*

Conventions:
* The digits are `Nat.digits 10 p`; a rearrangement is any list `l` that is a permutation of it,
  read back with `Nat.ofDigits 10`.
* `main` states the affirmative answer (expected, for instance, if there are infinitely many
  repunit primes).
-/

namespace OMA.S_mo_514708

/-- `p` is a permutable prime. -/
def Permutable (p : ℕ) : Prop :=
  p.Prime ∧ ∀ l : List ℕ, l.Perm (Nat.digits 10 p) → (Nat.ofDigits 10 l).Prime

/-- The question of mo-514708, in the affirmative. -/
theorem main : {p : ℕ | Permutable p}.Infinite := by
  sorry

end OMA.S_mo_514708
