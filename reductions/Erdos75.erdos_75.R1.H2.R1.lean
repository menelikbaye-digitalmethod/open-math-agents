import OMAReductions.R_Erdos75_erdos_75_R1

-- Reduction Erdos75.erdos_75.R1.H2.R1 of step Erdos75.erdos_75.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power & `k = 1` Discharge Reduction of Erdős Problem 75 (`R1.H2.R1`)

Reduces `OMA.R_Erdos75_erdos_75_R1.H2` completely out of `ℝ`, `Real.rpow`, and `Filter.atTop`
while discharging `k = 1` from `k = 2` (since `n < I.card ^ 2` for `n ≥ 2` forces `2 ≤ I.card`,
so `1 = n ^ 0 < I.card`): for every `k ≥ 2`, there exists `N` such that every `n`-element
`S : Finset V` (`n ≥ N`) contains an independent subset `I ⊆ S` with `n ^ (k - 1) < I.card ^ k`.
-/

namespace OMA.R_Erdos75_erdos_75_R1_H2_R1

open Cardinal Filter
open scoped Classical

def H1 : Prop :=
  (∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset V,
      S.card = n →
      ∃ I : Finset V,
        I ⊆ S ∧
        G.IsIndepSet (I : Set V) ∧
        n ^ (k - 1) < I.card ^ k) →
  (
    ∃ (V : Type) (G : SimpleGraph V),
      G.chromaticCardinal = ℵ_ 1 ∧
      #V = ℵ_ 1 ∧
      ∀ k : ℕ, 1 ≤ k →
        ∀ᶠ n : ℕ in atTop, ∀ S : Finset V,
          S.card = n →
          ∃ I : Finset V,
            I ⊆ S ∧
            G.IsIndepSet (I : Set V) ∧
            (I.card : ℝ) > (n : ℝ) ^ (1 - (1 : ℝ) / (k : ℝ))
  )

def H2 : Prop :=
  ∃ (V : Type) (G : SimpleGraph V),
    G.chromaticCardinal = ℵ_ 1 ∧
    #V = ℵ_ 1 ∧
    ∀ k : ℕ, 2 ≤ k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ S : Finset V,
      S.card = n →
      ∃ I : Finset V,
        I ⊆ S ∧
        G.IsIndepSet (I : Set V) ∧
        n ^ (k - 1) < I.card ^ k

theorem main : H1 → H2 → OMA.R_Erdos75_erdos_75_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos75_erdos_75_R1_H2_R1
