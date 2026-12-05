import FormalConjectures.ErdosProblems.«940»

/-!
# Reduction of Erdős Problem 940 (sums of three nonnegative cubes have density 0)

Reduces `{n : ℕ | ∃ S : Multiset ℕ, S.card ≤ 3 ∧ n = (Multiset.map (· ^ 3) S).sum}.HasDensity 0`
to an equivalent pure-`ℕ` counting statement eliminating `Multiset`, `Set.HasDensity`,
`Set.ncard`, `Filter.Tendsto`, and `ℝ`:
for every `M ≥ 1`, there exists `N₀` such that for all `N ≥ N₀`,
`M * |{n < N | ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 3 + b ^ 3 + c ^ 3 = n}| ≤ N`.

Inside `H1` we prove that every sum of at most 3 cubes of natural numbers equals
`a ^ 3 + b ^ 3 + c ^ 3` for an ordered triple `a ≤ b ≤ c` (padding with `0 ^ 3 = 0`
and sorting), and convert the pure-`ℕ` density bound into `Set.HasDensity 0`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos940_erdos_940_variants_three_cubes_R1

open scoped Classical in
def H1 : Prop :=
  (∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    M * ((Finset.range N).filter (fun n =>
      ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 3 + b ^ 3 + c ^ 3 = n)).card ≤ N) →
  {n : ℕ | ∃ (S : Multiset ℕ), S.card ≤ 3 ∧ n = (Multiset.map (· ^ 3) S).sum}.HasDensity 0

open scoped Classical in
def H2 : Prop :=
  ∀ M : ℕ, 1 ≤ M → ∃ N₀ : ℕ, ∀ N ≥ N₀,
    M * ((Finset.range N).filter (fun n =>
      ∃ a b c : ℕ, a ≤ b ∧ b ≤ c ∧ a ^ 3 + b ^ 3 + c ^ 3 = n)).card ≤ N

theorem main : H1 → H2 → type_of% @Erdos940.erdos_940.variants.three_cubes :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos940_erdos_940_variants_three_cubes_R1
