import Mathlib

namespace OMA.S_oeis_a349827

/-- A349824 counts prime factors with multiplicity and multiplies their
count by their sum. The empty factor list gives the prescribed value at 0. -/
def step (n : ℕ) : ℕ := n.primeFactorsList.length * n.primeFactorsList.sum

def terminal (n : ℕ) : Prop :=
  n = 0 ∨ n.Prime ∨ n = 27 ∨ n = 30 ∨ n = 28 ∨ n = 33

/-- Every trajectory reaches one of the listed fixed points or the
2-cycle with vertices 28 and 33. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, terminal (step^[k] n) := by
  sorry

end OMA.S_oeis_a349827
