import FormalConjectures.ErdosProblems.«141»

namespace OMA.R_Erdos141_erdos_141_variants_eleven_R1

/--
Reduces Erdős Problem 141 (11 consecutive primes in arithmetic progression) to finding
an initial prime `p > 11` and a positive multiple `2310 * k` of the primorial `11# = 2310`
such that `p + i * (2310 * k)` is prime for all `i < 11` and no integer strictly between
consecutive terms is prime.
-/
def H1 : Prop :=
  (∃ p k : ℕ, 11 < p ∧ 0 < k ∧
    (∀ i < 11, Nat.Prime (p + i * (2310 * k))) ∧
    (∀ i < 10, ∀ m : ℕ, p + i * (2310 * k) < m → m < p + (i + 1) * (2310 * k) → ¬ Nat.Prime m)) →
  ∃ (s : Set ℕ), Erdos141.Set.IsAPAndPrimeProgressionOfLength s 11

def H2 : Prop :=
  ∃ p k : ℕ, 11 < p ∧ 0 < k ∧
    (∀ i < 11, Nat.Prime (p + i * (2310 * k))) ∧
    (∀ i < 10, ∀ m : ℕ, p + i * (2310 * k) < m → m < p + (i + 1) * (2310 * k) → ¬ Nat.Prime m)

theorem main : H1 → H2 → type_of% @Erdos141.erdos_141.variants.eleven :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos141_erdos_141_variants_eleven_R1
