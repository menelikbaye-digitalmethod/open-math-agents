import FormalConjectures.ErdosProblems.«935»

/-!
# Erdős Problem 935 (i): an integer core with exponents `2 + 1/j`

The target asks, for every `ε > 0` and `ℓ ≥ 1`, that eventually `Q₂(n(n+1)⋯(n+ℓ)) < n^(2+ε)`. `H2` is the
integer core: for every `j ≥ 1` and `ℓ ≥ 1`, eventually `Q₂(⋯)^j < n^(2j+1)` (natural powers). `H1` is the bridge:
given `ε`, pick `j` with `1/j < ε`; then `Q₂ = (Q₂^j)^(1/j) < (n^(2j+1))^(1/j) = n^(2+1/j) ≤ n^(2+ε)` for `n ≥ 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos935_erdos_935_parts_i_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `Q₂^j < n^(2j+1)` for every `j ≥ 1` give `Q₂ < n^(2+ε)` for every `ε > 0`. -/
def H1 : Prop :=
  (∀ j : ℕ, 0 < j → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m)) ^ j < n ^ (2 * j + 1)) →
    ∀ ε : ℝ, 0 < ε → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      ((Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m) : ℕ) : ℝ) < (n : ℝ) ^ (2 + ε)

/-- Integer core: for every `j ≥ 1` and `ℓ ≥ 1`, eventually `Q₂(n ⋯ (n+ℓ))^j < n^(2j+1)`. -/
def H2 : Prop :=
  ∀ j : ℕ, 0 < j → ∀ ℓ : ℕ, 1 ≤ ℓ → ∀ᶠ n : ℕ in atTop,
      (Erdos367.B 2 (∏ m ∈ Finset.Icc n (n + ℓ), m)) ^ j < n ^ (2 * j + 1)

theorem main : H1 → H2 → type_of% @Erdos935.erdos_935.parts.i := fun h1 h2 => h1 h2

end OMA.R_Erdos935_erdos_935_parts_i_R2
