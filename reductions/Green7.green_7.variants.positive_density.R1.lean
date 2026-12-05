import FormalConjectures.GreensOpenProblems.«7»

/-!
# Green Problem 7 (positive density of Ulam sequences): an integer core

The target is `upperDensity (range a) > 0` for every Ulam sequence `a`, a real `limsup` of partial
densities. `H2` is the integer core: for every Ulam sequence there is a natural `m ≥ 1` with
`N ≤ m · |range a ∩ [0, N)|` for arbitrarily large `N ≥ 1`. `H1` is the bridge: the partial
density is then frequently at least `1/m`, the partial densities are bounded by `1`, so the
`limsup` is at least `1/m > 0`.
-/

-- Credit: @dogaozden

namespace OMA.R_Green7_green_7_variants_positive_density_R1

open Nat Set Filter

/-- Bridge: a frequent integer lower bound on the counting function gives positive upper density. -/
def H1 : Prop :=
  (∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a → ∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
      N ≤ m * (Set.range a ∩ Set.Iio N).ncard) →
    ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a → Set.upperDensity (Set.range a) > 0

/-- Integer core: `|range a ∩ [0, N)| ≥ N / m` for arbitrarily large `N`. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Erdos342.IsUlamSequence a → ∃ m : ℕ, 1 ≤ m ∧ ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧
    N ≤ m * (Set.range a ∩ Set.Iio N).ncard

theorem main : H1 → H2 → type_of% @Green7.green_7.variants.positive_density := fun h1 h2 => h1 h2

end OMA.R_Green7_green_7_variants_positive_density_R1
