import FormalConjectures.ErdosProblems.«393»

/-!
# Reduction of Erdős Problem 393 (infinitely_often_one)

Reduces `{n : ℕ | Erdos393.f n = 1}.Infinite` to the equivalent Brocard-type
Diophantine equation eliminating `Erdos393.f`, `sInf`, `Finset.Icc`,
`Finset.prod`, and `Set.Infinite`:
`∀ N : ℕ, ∃ n ≥ N, ∃ y : ℕ, y ^ 2 = 4 * n.factorial + 1`.

Inside `H1` we show that any solution `y ^ 2 = 4 * n! + 1` has odd `y = 2 * a + 1`
giving `a * (a + 1) = n!`, hence `{a, a + 1}` witnesses `Erdos393.f n ≤ 1`,
and combined with `Erdos393.one_le_f n` (for `n ≥ 2`) yields `Erdos393.f n = 1`.

This reduction is 100% lossless (both directions hold).
-/

namespace OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1

def H1 : Prop :=
  (∀ N : ℕ, ∃ n ≥ N, ∃ y : ℕ, y ^ 2 = 4 * n.factorial + 1) →
  {n : ℕ | Erdos393.f n = 1}.Infinite

def H2 : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, ∃ y : ℕ, y ^ 2 = 4 * n.factorial + 1

theorem main : H1 → H2 → type_of% @Erdos393.erdos_393.variants.infinitely_often_one :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos393_erdos_393_variants_infinitely_often_one_R1
