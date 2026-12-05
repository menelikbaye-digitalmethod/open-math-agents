import FormalConjectures.ErdosProblems.«155»

open Filter

namespace OMA.R_Erdos155_erdos_155_R2

/-- Resolving the trivial case `|A ∩ (N, N + k]| ≤ 1` directly by restriction `A ∩ [1, N]` and
unpacking `Finset.maxSidonSubsetCard` via `Finset.sup` realization eliminates `Erdos155.F`,
`Finset.maxSidonSubsetCard`, `IsSidon`, `Finset.powerset`, `Finset.sup`, and `∀ᶠ`, reducing
Erdős Problem 155 to comparing Sidon sets in `[1, N + k]` with at least two tail elements
against Sidon sets in `[1, N]`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + k) →
        2 ≤ (A.filter (fun x => N < x)).card →
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) →
        ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
          (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d) ∧
          A.card ≤ B.card + 1) →
  ∀ k ≥ 1, ∀ᶠ N in atTop, Erdos155.F (N + k) ≤ Erdos155.F N + 1

/-- For every `k ≥ 1`, for all sufficiently large `N`, every Sidon subset `A ⊆ [1, N + k]`
containing at least two elements above `N` has `|A| ≤ |B| + 1` for some Sidon subset
`B ⊆ [1, N]`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 (N + k) →
      2 ≤ (A.filter (fun x => N < x)).card →
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) →
      ∃ B : Finset ℕ, B ⊆ Finset.Icc 1 N ∧
        (∀ a ∈ B, ∀ b ∈ B, ∀ c ∈ B, ∀ d ∈ B, a + b = c + d → a = c ∨ a = d) ∧
        A.card ≤ B.card + 1

theorem main : H1 → H2 → type_of% @Erdos155.erdos_155 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos155_erdos_155_R2
