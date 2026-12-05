import OMAStatements.S_oeis_a287251

/-!
# OEIS A287251: an integer core with `Nat.log 3`

The statement bounds `preimageCount n` for large even `n` by `C (log n)^k` with real `k > 0` and `C`.
`H2` is the integer core: natural `k ≥ 1` and `C` with `preimageCount n ≤ C (log₃ n)^k`, where
`log₃ = Nat.log 3`. `H1` is the bridge: `3^(log₃ n) ≤ n` and `log 3 > 1` give `log₃ n ≤ log n`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a287251_R1

open OMA.S_oeis_a287251

/-- Integer core: natural `k ≥ 1`, `C`, `N` with `preimageCount n ≤ C (Nat.log 3 n)^k` for even `n ≥ N`. -/
def H2 : Prop :=
  ∃ k : ℕ, 0 < k ∧ ∃ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    preimageCount n ≤ C * Nat.log 3 n ^ k

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∃ k : ℕ, 0 < k ∧ ∃ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    preimageCount n ≤ C * Nat.log 3 n ^ k) →
  ∃ k : ℝ, 0 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
    (preimageCount n : ℝ) ≤ C * (Real.log n) ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287251.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a287251_R1
