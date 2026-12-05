import OMAReductions.R_Erdos423_erdos_423_R1

-- Reduction Erdos423.erdos_423.R1.H3.R1 of step Erdos423.erdos_423.R1.H3
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Subtraction-Free Dyadic Reduction of Erdős Problem 423 (`R1.H3.R1`)

Reduces `OMA.R_Erdos423_erdos_423_R1.H3` completely out of `Tendsto`, `𝓝 0`, `ℝ`, division,
and truncated `ℕ`-subtraction into the pure-`ℕ` multiplicative bound
`m * a (2 ^ k) ≤ (m + 1) * 2 ^ k` for every `m ≥ 1` and all sufficiently large `k`.
-/

namespace OMA.R_Erdos423_erdos_423_R1_H3_R1

open Filter Asymptotics Topology
open Erdos423

def H1 : Prop :=
  (∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      m * a (2 ^ k) ≤ (m + 1) * 2 ^ k) →
  (
    ∀ a : ℕ → ℕ, IsHofstadterSeq a →
      Tendsto (fun k : ℕ => ((a (2 ^ k) - 2 ^ k : ℕ) : ℝ) / (2 ^ k : ℝ)) atTop (𝓝 0)
  )

def H2 : Prop :=
  ∀ a : ℕ → ℕ, IsHofstadterSeq a →
    ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      m * a (2 ^ k) ≤ (m + 1) * 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos423_erdos_423_R1.H3 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos423_erdos_423_R1_H3_R1
