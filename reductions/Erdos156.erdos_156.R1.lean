import FormalConjectures.ErdosProblems.«156»

open Filter

namespace OMA.R_Erdos156_erdos_156_R1

/-- Proving the classical `(A + A - A) ∪ (A + A)/2` covering characterization of maximal Sidon
sets and clearing the cube root `N ^ (1 / 3)` eliminates `minMaximalSidonSet`,
`IsMaximalSidonSetIn`, `IsSidon`, `sInf`, `powerset`, `=O[atTop]`, `rpow`, and `ℝ`, reducing
Erdős Problem 156 to pure-`ℕ` cubic-size Sidon sets blocking every external element of `[1, N]`. -/
def H1 : Prop :=
  (∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card ^ 3 ≤ C ^ 3 * N ∧
        (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) ∧
        ∀ x ∈ Finset.Icc 1 N, x ∉ A →
          (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x + a = b + c) ∨
          (∃ a ∈ A, ∃ b ∈ A, 2 * x = a + b)) →
  (fun N ↦ (Erdos156.minMaximalSidonSet N : ℝ)) =O[atTop] (fun N ↦ (N : ℝ) ^ (1 / 3 : ℝ))

/-- There exist `C ≥ 1` and `N₀` such that for every `N ≥ N₀`, some Sidon subset `A ⊆ [1, N]`
satisfies `|A| ^ 3 ≤ C ^ 3 * N` and blocks every `x ∈ [1, N] \ A` via `x + a = b + c` or
`2 * x = a + b` with `a, b, c ∈ A`. -/
def H2 : Prop :=
  ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N : ℕ, N₀ ≤ N →
    ∃ A : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ A.card ^ 3 ≤ C ^ 3 * N ∧
      (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, a + b = c + d → a = c ∨ a = d) ∧
      ∀ x ∈ Finset.Icc 1 N, x ∉ A →
        (∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x + a = b + c) ∨
        (∃ a ∈ A, ∃ b ∈ A, 2 * x = a + b)

theorem main : H1 → H2 → type_of% @Erdos156.erdos_156 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos156_erdos_156_R1
