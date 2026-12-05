import OMAStatements.S_oeis_a035095

namespace OMA.R_oeis_a035095_R1

open OMA.S_oeis_a035095

/-- The terms are the smallest primes whose predecessors have the prescribed greatest prime
factor. -/
def H1 : Prop :=
  ∀ n : ℕ, a n = smallestPrimeWithGpf (Nat.nth Nat.Prime n)

/-- Wagstaff's quadratic upper bound for the terms. -/
def H2 : Prop :=
  ∀ n : ℕ, a n ≤ (Nat.nth Nat.Prime n) ^ 2 + 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a035095.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a035095_R1
