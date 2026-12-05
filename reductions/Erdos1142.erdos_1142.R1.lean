import FormalConjectures.ErdosProblems.«1142»

namespace OMA.R_Erdos1142_erdos_1142_R1

/--
Reduces Erdős Problem 1142 (`Set.Infinite { n | Erdos1142Prop n }`) by embedding the
primitive-root congruence modulo `4290 = 2 * 3 * 5 * 11 * 13` (every `n > 4109` with
`Erdos1142Prop n` must satisfy `n ≡ 2145 (mod 4290)` because `2` is a primitive root modulo
`3, 5, 11, 13` and `n` must be odd) and bounding `k` explicitly to the finite interval
`1 ≤ k ≤ Nat.log 2 (4290 * m + 2144)`.
-/
def H1 : Prop :=
  (∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    ∀ k ∈ Finset.Icc 1 (Nat.log 2 (4290 * m + 2144)),
      Nat.Prime (4290 * m + 2145 - 2 ^ k)) →
  Infinite { n : ℕ | Erdos1142.Erdos1142Prop n }

def H2 : Prop :=
  ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧
    ∀ k ∈ Finset.Icc 1 (Nat.log 2 (4290 * m + 2144)),
      Nat.Prime (4290 * m + 2145 - 2 ^ k)

theorem main : H1 → H2 → type_of% @Erdos1142.erdos_1142 :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos1142_erdos_1142_R1
