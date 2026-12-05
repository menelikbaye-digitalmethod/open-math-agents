import OMAStatements.S_oeis_a332878
import Mathlib

/-! The statement is a conjunction of four claims of the OEIS entry. The first one, that the
sequence is a permutation of the positive integers, is separated from the three claims about the
positions of the primes, so that it can be settled on its own. -/

namespace OMA.R_oeis_a332878_R1
open OMA.S_oeis_a332878

/-- The sequence is a permutation of the positive integers. -/
def H1 : Prop := Set.BijOn a {n | 1 ≤ n} {m | 1 ≤ m}

/-- The three claims about primes: they occur in increasing order, an odd prime `p` occurs
exactly after `2 ^ (p - 1)`, and it is followed by `2 * p`. -/
def H2 : Prop :=
  (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → (a i).Prime → (a j).Prime → a i < a j → i < j) ∧
  (∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → (a k = p ↔ a (k - 1) = 2 ^ (p - 1))) ∧
  (∀ p k : ℕ, p.Prime → 2 < p → 2 ≤ k → a k = p → a (k + 1) = 2 * p)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a332878.main :=
  fun h1 h2 => ⟨h1, h2⟩

end OMA.R_oeis_a332878_R1
