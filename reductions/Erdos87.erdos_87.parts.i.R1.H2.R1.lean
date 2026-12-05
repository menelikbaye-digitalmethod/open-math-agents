import OMAReductions.R_Erdos87_erdos_87_parts_i_R1

-- Reduction Erdos87.erdos_87.parts.i.R1.H2.R1 of step Erdos87.erdos_87.parts.i.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Chromatic Ramsey Reduction of Erdős Problem 87 Part (i) (`R1.H2.R1`)

Reduces `OMA.R_Erdos87_erdos_87_parts_i_R1.H2` completely out of `ε : ℝ`, `Filter.atTop`, and `ℝ`
into the pure natural-number inequality: for every `m ≥ 2` and sufficiently large `k`, every
`K_{k-1}`-free graph `G` with `χ(G) = k` and `m ^ k * Fintype.card V ≤ (m - 1) ^ k * R(k)`
satisfies `(m - 1) ^ k * R(k) < m ^ k * R(G)`. Since `1 - ε ≤ (m - 1) / m` pushes both the
vertex-count hypothesis and the Ramsey-number conclusion in the same direction, the reduction is
exact and lossless.
-/

namespace OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1

open SimpleGraph Filter Finset

def H1 : Prop :=
  (∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      ¬ completeGraph (Fin (k - 1)) ⊑ G →
      m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k →
      (m - 1) ^ k * diagonalRamsey k < m ^ k * diagonalGraphRamsey G) →
  (
    ∀ ε > (0 : ℝ), ε < 1 → ∀ᶠ k : ℕ in atTop,
      ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
        ¬ completeGraph (Fin (k - 1)) ⊑ G →
        (Fintype.card V : ℝ) ≤ (1 - ε) ^ k * (diagonalRamsey k : ℝ) →
        (diagonalGraphRamsey G : ℝ) > (1 - ε) ^ k * (diagonalRamsey k : ℝ)
  )

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V), G.chromaticNumber = (k : ℕ∞) →
      ¬ completeGraph (Fin (k - 1)) ⊑ G →
      m ^ k * Fintype.card V ≤ (m - 1) ^ k * diagonalRamsey k →
      (m - 1) ^ k * diagonalRamsey k < m ^ k * diagonalGraphRamsey G

theorem main : H1 → H2 → OMA.R_Erdos87_erdos_87_parts_i_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos87_erdos_87_parts_i_R1_H2_R1
