import OMAStatements.S_erdos_870

/-!
# Erdős 870: a cleared-constant core with `c = 1/(m+1)`

The target asks, for each `k ≥ 3`, for a real `c > 0` such that every basis `A` of order `k` with
`r_k(A, n) ≥ c log n` eventually contains a minimal basis of order `k`. `H2` is the cleared-constant core: a natural
`m` such that every basis with `log n ≤ (m+1) r_k(A, n)` eventually contains a minimal basis. `H1` is the bridge:
`c = 1/(m+1)`, since `c log n ≤ r` is the same as `log n ≤ (m+1) r`.
-/

-- Credit: @dogaozden

namespace OMA.R_erdos_870_R1

open Filter Asymptotics

/-- Bridge: the natural `m` core gives the statement with `c = 1/(m+1)`. -/
def H1 : Prop :=
  (∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, ∀ A : Set ℕ, OMA.S_erdos_870.IsBasisOfOrder A k →
      (∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ ((m : ℝ) + 1) * OMA.S_erdos_870.r A k n) →
        ∃ B ⊆ A, OMA.S_erdos_870.IsMinimalBasisOfOrder B k) →
    ∀ k : ℕ, 3 ≤ k → ∃ c : ℝ, 0 < c ∧ ∀ A : Set ℕ, OMA.S_erdos_870.IsBasisOfOrder A k →
      (∀ᶠ n : ℕ in Filter.atTop, c * Real.log n ≤ OMA.S_erdos_870.r A k n) →
        ∃ B ⊆ A, OMA.S_erdos_870.IsMinimalBasisOfOrder B k

/-- Core: for `k ≥ 3`, a natural `m` such that every basis with `log n ≤ (m+1) r_k(A,n)` eventually contains a minimal basis. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ m : ℕ, ∀ A : Set ℕ, OMA.S_erdos_870.IsBasisOfOrder A k →
      (∀ᶠ n : ℕ in Filter.atTop, Real.log n ≤ ((m : ℝ) + 1) * OMA.S_erdos_870.r A k n) →
        ∃ B ⊆ A, OMA.S_erdos_870.IsMinimalBasisOfOrder B k

theorem main : H1 → H2 → type_of% @OMA.S_erdos_870.main := fun h1 h2 => h1 h2

end OMA.R_erdos_870_R1
