import FormalConjectures.ErdosProblems.«626»

/-!
# Erdős Problem 626 (even-girth conjecture): an integer core over the error terms `1/j`

The target quantifies over real `ε > 0` with the real powers `n^(2/(m+2) - ε)` and `n^(2/m + ε)`.
`H2` is the integer core: for even `m ≥ 2` and every `j ≥ 1`, eventually
`n^(2j) ≤ h(m,n)^(j(m+2)) n^(m+2)` and `h(m,n)^(jm) ≤ n^(2j+m)` (natural powers only).
`H1` is the bridge: `(n^(2/(m+2) - 1/j))^(j(m+2)) n^(m+2) = n^(2j)` and `(n^(2/m + 1/j))^(jm) = n^(2j+m)`,
so roots give `n^(2/(m+2) - 1/j) ≤ h(m,n) ≤ n^(2/m + 1/j)`, and for `ε > 0` we pick `j` with `1/j ≤ ε`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2

open Filter
open scoped Topology

/-- Bridge: the two-sided integer bounds for every `j` give the real `ε` statement. -/
def H1 : Prop :=
  (∀ m : ℕ, Even m → 2 ≤ m → ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop,
      n ^ (2 * j) ≤ Erdos626.h m n ^ (j * (m + 2)) * n ^ (m + 2) ∧
        Erdos626.h m n ^ (j * m) ≤ n ^ (2 * j + m)) →
    ∀ m : ℕ, Even m → 2 ≤ m → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (2 / ((m : ℝ) + 2) - ε) ≤ (Erdos626.h m n : ℝ) ∧
        (Erdos626.h m n : ℝ) ≤ (n : ℝ) ^ (2 / (m : ℝ) + ε)

/-- Integer core: eventually `n^(2j) ≤ h^(j(m+2)) n^(m+2)` and `h^(jm) ≤ n^(2j+m)`. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → 2 ≤ m → ∀ j : ℕ, 0 < j → ∀ᶠ n : ℕ in atTop,
    n ^ (2 * j) ≤ Erdos626.h m n ^ (j * (m + 2)) * n ^ (m + 2) ∧
      Erdos626.h m n ^ (j * m) ≤ n ^ (2 * j + m)

theorem main : H1 → H2 → type_of% @Erdos626.erdos_626.variants.h_even_conjecture :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos626_erdos_626_variants_h_even_conjecture_R2
