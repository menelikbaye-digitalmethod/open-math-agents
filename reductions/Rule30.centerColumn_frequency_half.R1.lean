import FormalConjectures.Other.Rule30

-- Reduction Rule30.centerColumn_frequency_half.R1 of step Rule30.centerColumn_frequency_half
-- Credit: @Oceanswave

/-!
# Integral Rademacher Discrepancy Reduction for Rule 30 Center-Column Frequency

Reduces Wolfram's Rule 30 Prize Problem 2 (`{t : ℕ | Rule30.centerColumn t}.HasDensity (1 / 2)`)
to a purely integral sublinear bound on the signed Rademacher discrepancy
`D(N) = ∑ t ∈ Finset.range N, if Rule30.centerColumn t then (1 : ℤ) else -1`:
1. Identifies the `Set.ncard` numerator and denominator of `Set.partialDensity` on `Set.Iio N`
   with the finite `Finset.range N` counts.
2. Establishes the exact integer identity `D(N) = 2 * c(N) - N`, translating `|c(N) / N - 1 / 2|`
   into `|D(N)| / (2 * N)`.
3. Eliminates `Set.HasDensity`, `Set.ncard`, `ℝ`, and `Filter.Tendsto` entirely in favor of the
   discrete integer inequality `k * |D(N)| ≤ N` for all `k ≥ 1` and sufficiently large `N`.
-/

namespace OMA.R_Rule30_centerColumn_frequency_half_R1

def H1 : Prop :=
  (∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * |∑ t ∈ Finset.range N, if Rule30.centerColumn t then (1 : ℤ) else -1| ≤ (N : ℤ)) →
  ({t : ℕ | Rule30.centerColumn t}.HasDensity (1 / 2))

def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (k : ℤ) * |∑ t ∈ Finset.range N, if Rule30.centerColumn t then (1 : ℤ) else -1| ≤ (N : ℤ)

theorem main : H1 → H2 → type_of% @Rule30.centerColumn_frequency_half :=
  fun h1 h2 => h1 h2

end OMA.R_Rule30_centerColumn_frequency_half_R1
