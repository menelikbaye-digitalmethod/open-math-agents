import OMAStatements.S_oeis_a247867

/-!
Reduction oeis-a247867.R1: a prime in [k sqrt k, k sqrt(k+2)] for lesser twin primes k, split at 1000.
-/

-- Credit: @gblacher2

namespace OMA.R_oeis_a247867_R1

open OMA.S_oeis_a247867

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 1000 → k.Prime → (k + 2).Prime → 5 ≤ k → ∃ p : ℕ, p.Prime ∧ k ^ 3 ≤ p ^ 2 ∧ p ^ 2 ≤ k ^ 2 * (k + 2)

def H2 : Prop :=
  ∀ k : ℕ, 1000 < k → k.Prime → (k + 2).Prime → 5 ≤ k → ∃ p : ℕ, p.Prime ∧ k ^ 3 ≤ p ^ 2 ∧ p ^ 2 ≤ k ^ 2 * (k + 2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a247867.main := by
  intro h1 h2 k hk hk2 h5
  rcases Nat.lt_or_ge 1000 k with h | h
  · exact h2 k h hk hk2 h5
  · exact h1 k h hk hk2 h5

end OMA.R_oeis_a247867_R1
