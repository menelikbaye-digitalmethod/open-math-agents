import OMAStatements.S_oeis_a339817

/-!
# Reduction R1 for oeis-a339817 (Lehmer's totient problem)

Split by whether `n` is squarefree. `H1` is the classical easy half: if `p ^ 2 ∣ n` then
`p ∣ φ(n)` and `p ∣ n`, so `p` cannot divide `n - 1 = y φ(n)`. `H2` is the squarefree case,
the open core of Lehmer's totient problem.
-/

namespace OMA.R_oeis_a339817_R1

/-- Non-squarefree composites. -/
def H1 : Prop :=
  ∀ n y : ℕ, 1 < n → ¬ Squarefree n → y * Nat.totient n ≠ n - 1

/-- Squarefree composites. -/
def H2 : Prop :=
  ∀ n y : ℕ, 1 < n → ¬ n.Prime → Squarefree n → y * Nat.totient n ≠ n - 1

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a339817.main := by
  intro h1 h2 n y hn hnp
  by_cases hsq : Squarefree n
  · exact h2 n y hn hnp hsq
  · exact h1 n y hn hsq

end OMA.R_oeis_a339817_R1
