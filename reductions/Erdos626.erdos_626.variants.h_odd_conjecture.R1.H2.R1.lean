import OMAReductions.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1

-- Reduction Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2.R1 of step Erdos626.erdos_626.variants.h_odd_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Pure-`ℕ` Integer-Power Reduction of Erdős Problem 626 (Odd Girth Lower Bound, `R1.H2.R1`)

Reduces `OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1.H2` completely out of `ℝ`,
`Real.rpow`, `Filter.atTop`, and `ε > 0` into the pure-`ℕ` polynomial-power bound
`n ^ (2 * r - (m + 1)) ≤ (Erdos626.h m n) ^ (r * (m + 1))` for all integers `r ≥ m + 1`,
lifting back via `r = max (m + 1) ⌈1 / ε⌉₊` and `(r * (m + 1))`-th roots.
-/

namespace OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1

open Filter Topology

def H1 : Prop :=
  (∀ m : ℕ, Odd m → 5 ≤ m → ∀ r : ℕ, m + 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ^ (2 * r - (m + 1)) ≤ (Erdos626.h m n) ^ (r * (m + 1))) →
  (
    ∀ m : ℕ, Odd m → 5 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (2 / ((m : ℝ) + 1) - ε) ≤ (Erdos626.h m n : ℝ)
  )

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 5 ≤ m → ∀ r : ℕ, m + 1 ≤ r → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    n ^ (2 * r - (m + 1)) ≤ (Erdos626.h m n) ^ (r * (m + 1))

theorem main : H1 → H2 → OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos626_erdos_626_variants_h_odd_conjecture_R1_H2_R1
