import Mathlib

/-!
# The Baum–Welch emission update with column normalization

Source: https://mathoverflow.net/questions/98703/additional-constraint-baum-welch-for-hmms
Credit: @romechenko

The source imposes unit sums for every state and for every output symbol.
Summing all entries in both orders shows that their numbers must agree.
The expected counts are the fixed inputs to the emission update.
We use the exponential of the weighted log-likelihood, using the real
power convention at zero, so zero counts contribute a factor of one.

The row multiplier `α i` and the column multiplier `β j` enter the same
coordinate equation through their sum. Their indices distinguish the
two families of constraints. The inequality is needed at zero entries.
-/

namespace OMA.S_mo_98703

open scoped BigOperators

noncomputable def emissionLikelihood {n : ℕ}
    (counts emissions : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∏ i, ∏ j, Real.rpow (emissions i j) (counts i j)

theorem main :
    ∀ (n : ℕ) (counts : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ counts i j) →
      (∃ emissions ∈ doublyStochastic ℝ (Fin n),
        ∀ candidate ∈ doublyStochastic ℝ (Fin n),
          emissionLikelihood counts candidate ≤ emissionLikelihood counts emissions) ∧
      ∀ emissions ∈ doublyStochastic ℝ (Fin n),
        (∀ candidate ∈ doublyStochastic ℝ (Fin n),
          emissionLikelihood counts candidate ≤ emissionLikelihood counts emissions) ↔
        ∃ α β : Fin n → ℝ, ∀ i j,
          0 ≤ α i + β j ∧ counts i j = emissions i j * (α i + β j) := by
  sorry

end OMA.S_mo_98703
