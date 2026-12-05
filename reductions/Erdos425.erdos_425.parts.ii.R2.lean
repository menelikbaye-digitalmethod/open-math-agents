import FormalConjectures.ErdosProblems.«425»

/-!
# Erdős Problem 425 (ii): an integer core for the error term `n^((r+1)/(2r))`

The target asks, for every `r ≥ 1`, for a real `C > 0` with eventually `|A| ≤ π(n) + C n^((r+1)/(2r))` for
every admissible `A ⊆ [1, n]`. `H2` is the integer core: a natural `C` with eventually
`(|A| - π(n))^(2r) ≤ C n^(r+1)` (natural subtraction and powers). `H1` is the bridge: taking `2r`-th roots with real
powers, `|A| - π(n) ≤ C^(1/(2r)) n^((r+1)/(2r))`, so the bound holds with constant `C^(1/(2r)) + 1`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos425_erdos_425_parts_ii_R2

open Filter Asymptotics

/-- Bridge: the integer bound `(|A| - π(n))^(2r) ≤ C n^(r+1)` gives the real error-term bound. -/
def H1 : Prop :=
  (∀ r : ℕ, 1 ≤ r → ∃ C : ℕ,
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (A.card - Nat.primeCounting n) ^ (2 * r) ≤ C * n ^ (r + 1)) →
    ∀ r : ℕ, 1 ≤ r → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (A.card : ℝ) ≤ (Nat.primeCounting n : ℝ) +
        C * (n : ℝ) ^ (((r : ℝ) + 1) / (2 * r))

/-- Integer core: for every `r ≥ 1`, a natural `C` with eventually `(|A| - π(n))^(2r) ≤ C n^(r+1)`. -/
def H2 : Prop :=
  ∀ r : ℕ, 1 ≤ r → ∃ C : ℕ,
    ∀ᶠ n in atTop, ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 n → Erdos425.RProductsDistinct r A →
      (A.card - Nat.primeCounting n) ^ (2 * r) ≤ C * n ^ (r + 1)

theorem main : H1 → H2 → type_of% @Erdos425.erdos_425.parts.ii := fun h1 h2 => h1 h2

end OMA.R_Erdos425_erdos_425_parts_ii_R2
