import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H1
-- Credit: @cristian-frunze

/-!
# z = 11, a = 2 mod 12: split on whether 7 divides n

Setting: `n = 2 ^ a * 11 ^ e * (simple odd primes)`, `32 ∣ e`, `a = 2 mod 12`; bound `a`.
Then `5 ∣ 2 ^ a + 1` and `3 ∣ 5 + 1` are simple primes.

The frontier search of the merged `z = 13` sibling (step `...R1.H2.R1.H1.R1.H2`, proof by aroth01)
takes `z` as a parameter. Started for `z = 11` with `7` excluded, from the members `3, 5`, it closes
in 18 windows, which gives `a ≤ 63` when `7` does not divide `n`. With `7 ∣ n` it does not close:
`3, 5, 7` have weight `(4/3)(6/5)(8/7) = 64/35`, so the other simple primes must have product of
`1 + 1/p` just below `35/32`, and the search runs along near-solution chains of simple primes.
The same split is merged for `z = 19` (`...R2.H3.R2`).

* `H1`: `7` does not divide `n`. Proved by the frontier search with `7` excluded (it uses only
  `a = 2 mod 4`).
* `H2`: `7` divides `n` (so a simple prime `p = -1 mod 7` supplies `7`). The near-solution core.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H1_R1

-- H1: a is bounded when z = 11, a = 2 mod 12, and 7 does not divide n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 12 = 2 →
    ¬ 7 ∣ n →
    padicValNat 2 n ≤ A

-- H2: a is bounded when z = 11, a = 2 mod 12, and 7 divides n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 12 = 2 →
    7 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn hS he h20 h28 h12 => ?_⟩
  by_cases h7 : 7 ∣ n
  · exact (hB n hn hS he h20 h28 h12 h7).trans (le_max_right A B)
  · exact (hA n hn hS he h12 h7).trans (le_max_left A B)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H1_R1
