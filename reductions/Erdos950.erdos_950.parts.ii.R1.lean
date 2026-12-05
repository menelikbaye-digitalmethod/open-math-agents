import FormalConjectures.ErdosProblems.«950»

open Filter

namespace OMA.R_Erdos950_erdos_950_parts_ii_R1

/-- Reindexing `p < n` via the prime shift `d = n - p ∈ [1, n]` and applying the `EReal`
`limsup = ⊤` characterization eliminates `Erdos950.f`, `EReal`, `limsup`, and `ℝ`, reducing
Erdős Problem 950(ii) to arbitrarily large rational reciprocal sums of prime shifts `n - d`. -/
def H1 : Prop :=
  (∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
      (M : ℚ) ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ)) →
  atTop.limsup (fun n : ℕ ↦ (Erdos950.f n : EReal)) = ⊤

/-- For every `M` and `N`, there exists `n ≥ N` such that the rational reciprocal sum
`∑_{1 ≤ d ≤ n, n - d prime} 1 / d` is at least `M`. -/
def H2 : Prop :=
  ∀ M N : ℕ, ∃ n : ℕ, N ≤ n ∧
    (M : ℚ) ≤ ∑ d ∈ (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)), (1 : ℚ) / (d : ℚ)

theorem main : H1 → H2 → type_of% @Erdos950.erdos_950.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos950_erdos_950_parts_ii_R1
