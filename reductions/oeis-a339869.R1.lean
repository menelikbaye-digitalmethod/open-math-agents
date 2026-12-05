import OMAStatements.S_oeis_a339869

/-!
# Reduction R1 for oeis-a339869 (Lehmer's totient problem)

Split by whether `n` is squarefree. `H1` is the classical easy half: if `p ^ 2 ∣ n` then
`p ∣ φ(n)` and `p ∣ n`, so `p` cannot divide `n - 1 = k φ(n)`. `H2` is the squarefree case,
the open core of Lehmer's totient problem.
-/

namespace OMA.R_oeis_a339869_R1

/-- Non-squarefree composites. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 < n → ¬ Squarefree n → k * Nat.totient n ≠ n - 1

/-- Squarefree composites. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 < n → ¬ n.Prime → Squarefree n → k * Nat.totient n ≠ n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339869.main := by
  intro h1 h2 n k hn hnp
  by_cases hsq : Squarefree n
  · exact h2 n k hn hnp hsq
  · exact h1 n k hn hsq

end OMA.R_oeis_a339869_R1
