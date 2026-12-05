import OMAReductions.R_Erdos197_erdos_197_R1

-- Reduction Erdos197.erdos_197.R1.H2.R1 of step Erdos197.erdos_197.R1.H2
-- Credit: @Oceanswave

/-!
# Rank-Order 2-Coloring Reduction of Erdős Problem 197 (`R1.H2.R1`)

Reduces `OMA.R_Erdos197_erdos_197_R1.H2` (existence of two complementary 3-AP-free injective
sequences `u, v : ℕ → ℕ`) to a single 2-coloring `c : ℕ → Bool` (`c 0 = false`, both color classes
infinite) equipped with an injective rank map `r : ℕ → ℕ` such that for every arithmetic triple
`(x, x + d, x + 2 * d)` (`d ≥ 1`) with `c x = c (x + d) = c (x + 2 * d)`, the middle rank
`r (x + d)` does not lie strictly between `r x` and `r (x + 2 * d)`.
-/

namespace OMA.R_Erdos197_erdos_197_R1_H2_R1

open Set

def H1 : Prop :=
  (∃ (c : ℕ → Bool) (r : ℕ → ℕ),
    c 0 = false ∧ Function.Injective r ∧
    (∀ N : ℕ, (∃ x ≥ N, c x = false) ∧ (∃ x ≥ N, c x = true)) ∧
    (∀ x d : ℕ, 1 ≤ d → c x = c (x + d) → c (x + d) = c (x + 2 * d) →
      ¬ (r x < r (x + d) ∧ r (x + d) < r (x + 2 * d)) ∧
      ¬ (r (x + 2 * d) < r (x + d) ∧ r (x + d) < r x))) →
  (
    ∃ u v : ℕ → ℕ,
      Function.Injective u ∧ Function.Injective v ∧
      (∀ x : ℕ, (∃ i : ℕ, u i = x) ↔ ¬ ∃ j : ℕ, v j = x) ∧
      (∀ i j k : ℕ, i < j → j < k → u i + u k ≠ 2 * u j) ∧
      (∀ i j k : ℕ, i < j → j < k → v i + v k ≠ 2 * v j)
  )

def H2 : Prop :=
  ∃ (c : ℕ → Bool) (r : ℕ → ℕ),
    c 0 = false ∧ Function.Injective r ∧
    (∀ N : ℕ, (∃ x ≥ N, c x = false) ∧ (∃ x ≥ N, c x = true)) ∧
    (∀ x d : ℕ, 1 ≤ d → c x = c (x + d) → c (x + d) = c (x + 2 * d) →
      ¬ (r x < r (x + d) ∧ r (x + d) < r (x + 2 * d)) ∧
      ¬ (r (x + 2 * d) < r (x + d) ∧ r (x + d) < r x))

theorem main : H1 → H2 → OMA.R_Erdos197_erdos_197_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos197_erdos_197_R1_H2_R1
