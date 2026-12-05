import FormalConjectures.ErdosProblems.«1052»

/-!
# Erdős 1052: Wall's prime-factor-count threshold (`ω(n) ≤ 4` vs `ω(n) ≥ 5`)

Wall (1975) and Subbarao–Warren (1966) proved that the only unitary perfect numbers with at most
four distinct prime factors are `6 = 2 * 3`, `60 = 2^2 * 3 * 5`, and `90 = 2 * 3^2 * 5` (every
other unitary perfect number has at least five distinct prime factors, starting with
`87360 = 2^6 * 3 * 5 * 7 * 13`).

We split `Erdos1052.erdos_1052` into:
1. `H1`: every unitary perfect number with at most four distinct prime factors is `6`, `60`, or `90`.
2. `H2`: only finitely many unitary perfect numbers have at least five distinct prime factors.

Both statements are mathematically true if `Erdos1052.erdos_1052` holds; `H1` isolates the exact
classical finite classification for `ω(n) ≤ 4`, while `H2` restricts the open finiteness problem
to the genuine `ω(n) ≥ 5` regime (equivalently at least four distinct odd prime factors).
-/

namespace OMA.R_Erdos1052_erdos_1052_R7

/-- Wall's 1975 classification: every unitary perfect number with at most four distinct prime
factors is `6`, `60`, or `90`. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 4 →
    n = 6 ∨ n = 60 ∨ n = 90

/-- Open core: there are only finitely many unitary perfect numbers with at least five distinct
prime factors. -/
def H2 : Prop :=
  {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card}.Finite

theorem main : H1 → H2 → type_of% @Erdos1052.erdos_1052 := by
  intro h1 h2
  have hfin_small : ({6, 60, 90} : Set ℕ).Finite := by
    exact ((Set.finite_singleton 90).insert 60).insert 6
  have hsub : {n : ℕ | Erdos1052.IsUnitaryPerfect n} ⊆
      ({6, 60, 90} : Set ℕ) ∪ {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ 5 ≤ n.primeFactors.card} := by
    intro n hn
    by_cases hcard : n.primeFactors.card ≤ 4
    · left
      rcases h1 n hn hcard with rfl | rfl | rfl <;> simp
    · right
      exact ⟨hn, by omega⟩
  exact (hfin_small.union h2).subset hsub

end OMA.R_Erdos1052_erdos_1052_R7
