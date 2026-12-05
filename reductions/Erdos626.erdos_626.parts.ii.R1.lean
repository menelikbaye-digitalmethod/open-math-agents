import FormalConjectures.ErdosProblems.«626»

-- Reduction Erdos626.erdos_626.parts.ii.R1
-- Credit: @Oceanswave
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos626_erdos_626_parts_ii_R1

open Filter
open scoped Topology

def H1 : Prop :=
  (
  ∀ m : ℕ, 3 ≤ m → ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth →
      ∃ f : Fin n → Fin ⌊(n : ℝ) ^ (L + ε)⌋₊, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < (n : ℝ) ^ (L - ε) →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)
  ) →
  ∀ m : ℕ, ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (Erdos626.h m n : ℝ) / Real.log n) atTop (𝓝 L)

def H2 : Prop :=
  ∀ m : ℕ, 3 ≤ m → ∃ L : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (∀ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth →
      ∃ f : Fin n → Fin ⌊(n : ℝ) ^ (L + ε)⌋₊, ∀ u v : Fin n, G.Adj u v → f u ≠ f v) ∧
    (∃ G : SimpleGraph (Fin n), (m : ℕ∞) < G.egirth ∧
      ∀ k : ℕ, (k : ℝ) < (n : ℝ) ^ (L - ε) →
        ¬ ∃ f : Fin n → Fin k, ∀ u v : Fin n, G.Adj u v → f u ≠ f v)

theorem main : H1 → H2 → type_of% @Erdos626.erdos_626.parts.ii :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos626_erdos_626_parts_ii_R1
