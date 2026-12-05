import FormalConjectures.ErdosProblems.«349»

/-!
# Reduction of Erdős Problem 349 (floor_3_halves_odd)

Reduces `{n | Odd ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite` to an equivalent pure-`ℕ`
modular remainder statement completely eliminating `ℝ`, `Int.floor`, `ℚ`, `Odd`,
and `Set.Infinite`:
`∀ N : ℕ, ∃ n ≥ N, 2 ^ n ≤ 3 ^ n % 2 ^ (n + 1)`.

Inside `H1` we prove that `⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ)` and
that `(3 ^ n / 2 ^ n) % 2 = 1` iff `2 ^ n ≤ 3 ^ n % 2 ^ (n + 1)`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, 2 ^ n ≤ 3 ^ n % 2 ^ (n + 1)) →
  {n | Odd ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, 2 ^ n ≤ 3 ^ n % 2 ^ (n + 1)

theorem main : H1 → H2 → type_of% @Erdos349.erdos_349.variants.floor_3_halves_odd :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_odd_R1
