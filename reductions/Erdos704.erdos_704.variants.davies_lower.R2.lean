import FormalConjectures.ErdosProblems.«704»

/-!
# Erdős 704 (Davies lower): an integer core at the rationals `2 - 1/(m+1)`

The target asks that for every `c ∈ (0,2)`, eventually every proper colouring of the unit-distance graph of `ℝⁿ`
uses at least `cⁿ` colours. `H2` is the integer core along `c = (2m+1)/(m+1)`: eventually every colouring with `k`
colours has `(2m+1)ⁿ ≤ k (m+1)ⁿ`. `H1` is the bridge: for `c < 2` pick `m` with `1/(m+1) < 2 - c`, so
`c ≤ (2m+1)/(m+1)` and `cⁿ ≤ ((2m+1)/(m+1))ⁿ ≤ k`.
-/

-- Credit: @dogaozden

namespace OMA.R_Erdos704_erdos_704_variants_davies_lower_R2

open Filter Asymptotics

/-- Bridge: the integer bounds `(2m+1)ⁿ ≤ k (m+1)ⁿ` give `cⁿ ≤ k` for every `c ∈ (0,2)`. -/
def H1 : Prop :=
  (∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : ℕ, (Erdos704.unitDistanceGraph n).Colorable k → (2 * m + 1) ^ n ≤ k * (m + 1) ^ n) →
    ∀ c ∈ Set.Ioo (0 : ℝ) 2, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : ℕ, (Erdos704.unitDistanceGraph n).Colorable k → c ^ n ≤ (k : ℝ)

/-- Integer core: for each `m`, eventually every `k`-colouring has `(2m+1)ⁿ ≤ k (m+1)ⁿ`. -/
def H2 : Prop :=
  ∀ m : ℕ, ∀ᶠ n : ℕ in Filter.atTop,
      ∀ k : ℕ, (Erdos704.unitDistanceGraph n).Colorable k → (2 * m + 1) ^ n ≤ k * (m + 1) ^ n

theorem main : H1 → H2 → type_of% @Erdos704.erdos_704.variants.davies_lower := fun h1 h2 => h1 h2

end OMA.R_Erdos704_erdos_704_variants_davies_lower_R2
