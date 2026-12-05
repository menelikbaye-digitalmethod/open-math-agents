import Mathlib

/-!
# OEIS A321855: permutations with prime(k)*prime(f(k)) - 2 always prime

Source: https://oeis.org/A321855 (OEIS Foundation, CC BY-SA 4.0).

Entry: Number of permutations f of {1,...,n} such that prime(k)*prime(f(k)) - 2
is prime for every k = 1,...,n.

Conjecture (Zhi-Wei Sun): a(n) > 0 for all n > 0. Moreover, for each n > 0,
there is an even permutation f of {1,...,n} with prime(k)*prime(f(k)) - 2 prime
for all k = 1,...,n. Also, for any integer n > 2, there is an odd permutation f
of {1,...,n} with prime(k)*prime(f(k)) - 2 prime for all k = 1,...,n.

Formalization notes:
* All three sentences are stated, as a conjunction (the first follows from the
  second, and is kept for faithfulness).
* {1,...,n} is modelled by `Fin n`, the element k standing for k + 1, so
  prime(k+1) is `Nat.nth Nat.Prime k`. Relabelling by k ↦ k + 1 does not change
  the parity of a permutation.
* Even / odd permutations are those of sign 1 / -1 (`Equiv.Perm.sign`).
-/

namespace OMA.S_oeis_a321855

/-- f has the property: prime(k)*prime(f(k)) - 2 is prime for every k. -/
def Good {n : ℕ} (f : Equiv.Perm (Fin n)) : Prop :=
  ∀ k : Fin n, (Nat.nth Nat.Prime k * Nat.nth Nat.Prime (f k) - 2).Prime

/-- Sun's conjecture in A321855. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∃ f : Equiv.Perm (Fin n), Good f) ∧
    (∀ n : ℕ, 0 < n → ∃ f : Equiv.Perm (Fin n), Equiv.Perm.sign f = 1 ∧ Good f) ∧
    (∀ n : ℕ, 2 < n → ∃ f : Equiv.Perm (Fin n), Equiv.Perm.sign f = -1 ∧ Good f) := by
  sorry

end OMA.S_oeis_a321855
