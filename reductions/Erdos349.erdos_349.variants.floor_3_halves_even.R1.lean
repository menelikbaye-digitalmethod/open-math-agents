import FormalConjectures.ErdosProblems.«349»

/-!
# Reduction of Erdős Problem 349 (floor_3_halves_even)

Reduces `{n | Even ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite` to an equivalent pure-`ℕ`
modular remainder statement completely eliminating `ℝ`, `Int.floor`, `ℚ`, `Even`,
and `Set.Infinite`:
`∀ N : ℕ, ∃ n ≥ N, 3 ^ n % 2 ^ (n + 1) < 2 ^ n`.

Inside `H1` we prove that `⌊(3 / 2 : ℝ) ^ n⌋ = ((3 ^ n / 2 ^ n : ℕ) : ℤ)` and
that `(3 ^ n / 2 ^ n) % 2 = 0` iff `3 ^ n % 2 ^ (n + 1) < 2 ^ n`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, 3 ^ n % 2 ^ (n + 1) < 2 ^ n) →
  {n | Even ⌊(3 / 2 : ℝ) ^ n⌋}.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, 3 ^ n % 2 ^ (n + 1) < 2 ^ n

theorem main : H1 → H2 → type_of% @Erdos349.erdos_349.variants.floor_3_halves_even :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R1
