import FormalConjectures.ErdosProblems.«627»

-- Credit: @Oceanswave

open Filter
open scoped Topology

namespace OMA.R_Erdos627_erdos_627_R1

/-- Lossless pure-`ℕ` Cauchy-pinching reduction of Erdős Problem #627:
replaces `Real.logb 2 n` by `Nat.log 2 n` (ratio `→ 1`) and expresses convergence of
`maxChromaticCliqueRatio n / (n / (Nat.log 2 n)^2)` via pure-`ℕ` rational traps
`p / q ≤ v n ≤ p / q + 1 / k` using explicit proper vertex colorings and cliques, eliminating
`L`, `Tendsto`, `𝓝`, `maxChromaticCliqueRatio`, `⨆`, `chromaticNumber`, `cliqueNum`, `Real.logb`, and `ℝ`. -/
def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
      (∀ G : SimpleGraph (Fin n), ∃ c w : ℕ, 1 ≤ w ∧
        (∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
        (∃ s : Finset (Fin n), s.card = w ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) ∧
        k * q * c * (Nat.log 2 n) ^ 2 ≤ (k * p + q) * w * n) ∧
      (∃ G : SimpleGraph (Fin n), ∃ c w : ℕ, 1 ≤ c ∧ 1 ≤ w ∧
        (∀ f : Fin n → Fin (c - 1), ∃ u v : Fin n, G.Adj u v ∧ f u = f v) ∧
        (∀ s : Finset (Fin n), s.card = w + 1 → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v) ∧
        p * w * n ≤ q * c * (Nat.log 2 n) ^ 2)) →
  ∃ L : ℝ, Tendsto (fun n : ℕ ↦ Erdos627.maxChromaticCliqueRatio n / ((n : ℝ) / Real.logb 2 n ^ 2))
    atTop (𝓝 L)

/-- Pure-`ℕ` rational-interval pinching for `max_G (χ(G) * (Nat.log 2 n)^2) / (ω(G) * n)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ p q N : ℕ, 1 ≤ q ∧ 4 ≤ N ∧ ∀ n ≥ N,
    (∀ G : SimpleGraph (Fin n), ∃ c w : ℕ, 1 ≤ w ∧
      (∃ f : Fin n → Fin c, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
      (∃ s : Finset (Fin n), s.card = w ∧ ∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) ∧
      k * q * c * (Nat.log 2 n) ^ 2 ≤ (k * p + q) * w * n) ∧
    (∃ G : SimpleGraph (Fin n), ∃ c w : ℕ, 1 ≤ c ∧ 1 ≤ w ∧
      (∀ f : Fin n → Fin (c - 1), ∃ u v : Fin n, G.Adj u v ∧ f u = f v) ∧
      (∀ s : Finset (Fin n), s.card = w + 1 → ∃ u ∈ s, ∃ v ∈ s, u ≠ v ∧ ¬ G.Adj u v) ∧
      p * w * n ≤ q * c * (Nat.log 2 n) ^ 2)

theorem main : H1 → H2 → type_of% @Erdos627.erdos_627 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos627_erdos_627_R1
