import FormalConjectures.ErdosProblems.«536»

/-!
# Erdős Problem 536: an integer core over densities `1/k`

The target quantifies over real `ε > 0` and a real density condition `ε N ≤ |A|`. `H2` is the
integer core: for every `k ≥ 1`, eventually every `A ⊆ [1, N]` with `N ≤ k |A|` contains three
distinct `a, b, c` with pairwise equal least common multiples. `H1` is the bridge: given `ε > 0`,
pick `k` with `1/k < ε`; then `ε N ≤ |A|` gives `N ≤ k ε N ≤ k |A|`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos536_erdos_536_R2

open Finset Nat Filter

/-- Bridge: the integer density-`1/k` statements for every `k` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ k : ℕ, 0 < k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (A : Finset ℕ), A ⊆ Icc 1 N → N ≤ k * A.card →
      ∃ᵉ (a ∈ A) (b ∈ A) (c ∈ A), #{a, b, c} = 3 ∧ a.lcm b = b.lcm c ∧ b.lcm c = a.lcm c) →
    ∀ᵉ (ε > (0: ℝ)), ∀ᶠ N in atTop,
      ∀ (A : Finset ℕ), A ⊆ Icc 1 N → (ε * (N : ℝ)) ≤ (A.card : ℝ) →
      ∃ᵉ (a ∈ A) (b ∈ A) (c ∈ A), #{a, b, c} = 3 ∧ a.lcm b = b.lcm c ∧ b.lcm c = a.lcm c

/-- Integer core: for every `k ≥ 1`, eventually `N ≤ k |A|` with `A ⊆ [1, N]` forces three
distinct elements with pairwise equal least common multiples. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (A : Finset ℕ), A ⊆ Icc 1 N → N ≤ k * A.card →
    ∃ᵉ (a ∈ A) (b ∈ A) (c ∈ A), #{a, b, c} = 3 ∧ a.lcm b = b.lcm c ∧ b.lcm c = a.lcm c

theorem main : H1 → H2 → type_of% @Erdos536.erdos_536 := fun h1 h2 => h1 h2

end OMA.R_Erdos536_erdos_536_R2
