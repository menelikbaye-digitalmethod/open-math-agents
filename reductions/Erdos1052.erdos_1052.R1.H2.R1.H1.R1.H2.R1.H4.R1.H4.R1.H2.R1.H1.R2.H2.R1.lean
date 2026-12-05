import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H2
-- Credit: @cristian-frunze

/-!
# z = 17, a = 2 mod 4: split on whether 13 divides n

Setting: `n = 2 ^ a * 17 ^ e * (simple odd primes)`, `32 ∣ e`, `a = 2 mod 4`; bound `a`.
Then `5 ∣ 2 ^ a + 1` and `3 ∣ 5 + 1` are simple primes. The hypotheses `a % 20 ≠ 10` and
`a % 28 ≠ 14` hold anyway (`25` or `29` dividing `2 ^ a + 1` would give `5` or `3` a second source).

The frontier search of the `z = 13` sibling (step `...R2.H1.R1.H2` of the sibling reduction
`...R1.H1.R1`, open PR 44979) takes `z` as a parameter. Run for `z = 17` it does not close: it follows
near-solutions. `3, 5, 7, 13` have weight `(4/3)(6/5)(8/7)(14/13) = 2 * 64 / 65`, and chains such as
`67 = 4 * 17 - 1`, `1663 = 2 ^ 7 * 13 - 1`, `18223`, `78607`, `131071`, ... bring the product of
`1 + 1 / p` within `10 ^ (-38)` of `2`, inside the `2 ^ (-64)` tolerance the weight test needs.
Started instead with `13` excluded, the same search (same pruning, a Python port) closes in 7317 steps.

* `H1`: `13` does not divide `n`. Within reach of the frontier search with `13` excluded.
* `H2`: `13` divides `n` (so `7 ∣ n` too). The near-solution core: the search diverges here whether
  the source of `13` is `2 ^ a + 1` (`a = 6 mod 12`) or a simple prime, and also with `67` excluded.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1

-- H1: a is bounded when z = 17, a = 2 mod 4, and 13 does not divide n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 4 = 2 →
    ¬ 13 ∣ n →
    padicValNat 2 n ≤ A

-- H2: a is bounded when z = 17, a = 2 mod 4, and 13 divides n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    13 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn hS he h20 h28 h4 => ?_⟩
  by_cases h13 : 13 ∣ n
  · exact (hB n hn hS he h20 h28 h4 h13).trans (le_max_right A B)
  · exact (hA n hn hS he h4 h13).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H2_R1
