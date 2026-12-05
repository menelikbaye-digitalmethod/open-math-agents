import OMAStatements.S_oeis_a287238

/-!
# OEIS A287238: an integer core with `Nat.log 3`

The statement bounds `preimageCount n` for large even `n` by `C (log n)^k` with real `k > 1` and `C`.
`H2` is the integer core: natural `k > 1` and `C` with the bound `C (log₃ n)^k`, where
`log₃ = Nat.log 3`. `H1` is the bridge: `3^(log₃ n) ≤ n` and `log 3 > 1` give `log₃ n ≤ log n`,
so `C (log₃ n)^k ≤ C (log n)^k`.
-/

-- Credit: @dogaozden

namespace OMA.R_oeis_a287238_R1

open OMA.S_oeis_a287238

/-- Integer core: natural `k > 1`, `C`, `N` with `preimageCount n ≤ C (Nat.log 3 n)^k` for even `n ≥ N`. -/
def H2 : Prop :=
  ∃ k : ℕ, 1 < k ∧ ∃ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, Even n → N ≤ n →
    preimageCount n ≤ C * Nat.log 3 n ^ k

/-- Bridge: the integer core gives the statement as posed. -/
def H1 : Prop :=
  (∃ k : ℕ, 1 < k ∧ ∃ C : ℕ, ∃ N : ℕ, ∀ n : ℕ, Even n → N ≤ n →
    preimageCount n ≤ C * Nat.log 3 n ^ k) →
  ∃ k : ℝ, 1 < k ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ n : ℕ, Even n → N ≤ n →
    (preimageCount n : ℝ) ≤ C * (Real.log (n : ℝ)) ^ k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a287238.main := fun h1 h2 => h1 h2

end OMA.R_oeis_a287238_R1
