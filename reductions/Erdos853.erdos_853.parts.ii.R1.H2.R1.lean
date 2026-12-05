import OMAReductions.R_Erdos853_erdos_853_parts_ii_R1

-- Reduction Erdos853.erdos_853.parts.ii.R1.H2.R1 of step Erdos853.erdos_853.parts.ii.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` `Nat.log 2` & `Filter.atTop`-Free First-Gap Reduction of Erdős Problem 853(ii) (`R1.H2.R1`)

Reduces `OMA.R_Erdos853_erdos_853_parts_ii_R1.H2` completely out of `C : ℝ`, `ℝ`, `Real.log`,
and `Filter.atTop`: since `2 < Real.exp 1`, every `n ≥ 2` satisfies
`0 ≤ Real.log n ≤ Nat.log 2 n + 1`. Taking `M = Nat.ceil (max 0 C)` lifts the pure-`ℕ`
first-occurrence bound `M * (Nat.log 2 n + 1) ≤ primeGap (n + 1)` losslessly to
`C * Real.log n ≤ primeGap (n + 1)`.
-/

namespace OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1

open Filter Erdos853

def H1 : Prop :=
  (∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let g := primeGap (n + 1)
    0 < g → g % 2 = 0 →
      (∀ i ≤ n, primeGap i ≠ g) →
      (∀ t < g, 0 < t → t % 2 = 0 → ∃ i ≤ n, primeGap i = t) →
      M * (Nat.log 2 n + 1) ≤ g) →
  (
    ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
      let g := primeGap (n + 1)
      0 < g → g % 2 = 0 →
        (∀ i ≤ n, primeGap i ≠ g) →
        (∀ t < g, 0 < t → t % 2 = 0 → ∃ i ≤ n, primeGap i = t) →
        C * Real.log n ≤ g
  )

def H2 : Prop :=
  ∀ M : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    let g := primeGap (n + 1)
    0 < g → g % 2 = 0 →
      (∀ i ≤ n, primeGap i ≠ g) →
      (∀ t < g, 0 < t → t % 2 = 0 → ∃ i ≤ n, primeGap i = t) →
      M * (Nat.log 2 n + 1) ≤ g

theorem main : H1 → H2 → OMA.R_Erdos853_erdos_853_parts_ii_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos853_erdos_853_parts_ii_R1_H2_R1
