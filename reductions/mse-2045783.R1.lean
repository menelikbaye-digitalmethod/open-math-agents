import OMAStatements.S_mse_2045783

/-!
# Reduction R1 for mse-2045783

`n ∣ 1 + ∑_{k<n} k ^ (n - 1)` is the Giuga condition. Split by whether `n` is squarefree.
`H1` (non-squarefree `n` never satisfy it) is the classical easy half: if `p ^ 2 ∣ n`, the sum
modulo `p` is `n / p` copies of a full residue sum, hence `0`. `H2` is the squarefree case,
the open core of Giuga's conjecture.
-/

namespace OMA.R_mse_2045783_R1

/-- Non-squarefree `n` never satisfy the condition. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → ¬ Squarefree n → ¬ n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1)

/-- The squarefree case. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Squarefree n → n ∣ 1 + ∑ k ∈ Finset.range n, k ^ (n - 1) → n.Prime

theorem main : H1 → H2 → type_of% @OMA.S_mse_2045783.main := by
  intro h1 h2 n hn hd
  by_cases hsq : Squarefree n
  · exact h2 n hn hsq hd
  · exact absurd hd (h1 n hn hsq)

end OMA.R_mse_2045783_R1
