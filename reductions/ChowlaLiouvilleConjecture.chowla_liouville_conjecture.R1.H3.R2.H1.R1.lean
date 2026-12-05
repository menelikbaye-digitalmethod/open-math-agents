import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2

-- Reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H1.R1 of step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H1
-- Credit: @Oceanswave

/-!
# Quadratic-Subsequence Pure-Integer Reduction for Even-Order Chowla Correlations

Reduces `ChowlaLiouvilleConjecture.chowla_liouville_conjecture.R1.H3.R2.H1` (Cesàro decay of
`(k + 1)`-point Liouville correlations for odd `k ≥ 3`) to a pure-integer bound along the
sparse quadratic subsequence `N = t ^ 2`:
1. Parameterizes odd `k ≥ 3` directly as `k = 2 * r + 3` (`r : ℕ`).
2. Eliminates `Filter.Tendsto`, `nhds 0`, `ℝ`, and real division in favor of the pure `ℤ`
   inequality `(m : ℤ) * |S(t ^ 2)| ≤ t ^ 2` for every precision `m ≥ 1` and all `t ≥ T`.
3. Brackets any `N` between `t ^ 2` and `(t + 1) ^ 2` (`t = Nat.sqrt N`), using the 1-Lipschitz
   partial-sum bound `|S(N) - S(t ^ 2)| ≤ N - t ^ 2 ≤ 2 * t` to lift cancellation from squares
   `t ^ 2` to all sufficiently large `N`.
-/

open Filter Topology

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1

def H1 : Prop :=
  (∀ (r : ℕ) (g : Fin (2 * r + 3) → ℕ), StrictMono g → (∀ i : Fin (2 * r + 3), 0 < g i) →
    ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (m : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| ≤
        ((t ^ 2 : ℕ) : ℤ)) →
  (∀ k : ℕ, 3 ≤ k → Odd k → ∀ g : Fin k → ℕ, StrictMono g → (∀ i : Fin k, 0 < g i) →
    Tendsto
      (fun N : ℕ ↦
        (∑ n ∈ Finset.Icc 1 N,
          (ArithmeticFunction.liouville n : ℝ) *
            ∏ i : Fin k, (ArithmeticFunction.liouville (n + g i) : ℝ)) / (N : ℝ))
      atTop (𝓝 0))

def H2 : Prop :=
  ∀ (r : ℕ) (g : Fin (2 * r + 3) → ℕ), StrictMono g → (∀ i : Fin (2 * r + 3), 0 < g i) →
    ∀ m : ℕ, 1 ≤ m → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
      (m : ℤ) * |∑ n ∈ Finset.Icc 1 (t ^ 2),
        ArithmeticFunction.liouville n *
          ∏ i : Fin (2 * r + 3), ArithmeticFunction.liouville (n + g i)| ≤
        ((t ^ 2 : ℕ) : ℤ)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2.H1 :=
  fun h1 h2 => h1 h2

end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_R1_H3_R2_H1_R1
