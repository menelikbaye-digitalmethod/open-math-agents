import Mathlib

namespace OMA.S_arxiv_2511_14526

/-- Dirichlet's theorem on primes in arithmetic progressions: every positive
modulus and every residue class coprime to it contain infinitely many primes. -/
theorem main :
    ∀ a d : ℕ, 0 < d → Nat.Coprime a d →
      {p : ℕ | Nat.Prime p ∧ Nat.ModEq d p a}.Infinite := by sorry

end OMA.S_arxiv_2511_14526
