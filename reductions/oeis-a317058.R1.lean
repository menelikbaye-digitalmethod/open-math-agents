import OMAStatements.S_oeis_a317058

/-!
# Reduction R1 for oeis-a317058

With `m = n + 1`, the congruence `∑_{i=1}^{n} i ^ n ≡ n [MOD n + 1]` is the Giuga condition
`∑_{i=1}^{m-1} i ^ (m - 1) ≡ -1 [MOD m]`. Split by whether `n + 1` is squarefree. `H1`
(non-squarefree `n + 1` never satisfy it) is the classical easy half: if `p ^ 2 ∣ n + 1`,
the sum modulo `p` is `(n + 1) / p` copies of a full residue sum, hence `0`, while
`n ≡ -1 [MOD p]`. `H2` is the squarefree case, the open core of Giuga's conjecture.
-/

namespace OMA.R_oeis_a317058_R1

/-- Non-squarefree `n + 1`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ Squarefree (n + 1) → ¬ (∑ i ∈ Finset.Icc 1 n, i ^ n) ≡ n [MOD n + 1]

/-- Squarefree composite `n + 1`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ¬ (n + 1).Prime → Squarefree (n + 1) →
    ¬ (∑ i ∈ Finset.Icc 1 n, i ^ n) ≡ n [MOD n + 1]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317058.main := by
  intro h1 h2 n _ hnp hn2
  by_cases hsq : Squarefree (n + 1)
  · exact h2 n hn2 hnp hsq
  · exact h1 n hn2 hsq

end OMA.R_oeis_a317058_R1
