import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R1.H4.R1.H2.R1.H1.R2.H1.R1.H2
-- Credit: @cristian-frunze

/-!
# z = 11, a = 10 mod 12: two near-solution configurations

Setting: `n = 2 ^ a * 11 ^ e * (simple odd primes)`, `32 ∣ e`, `a = 10 mod 12`; bound `a`.
Since `a = 2 mod 4`, `5 ∣ 2 ^ a + 1`, and `3 ∣ 5 + 1`, so `3` and `5` are simple primes of `n`.

The frontier search of the merged `z = 13` proof (step `...R1.H2.R1.H1.R1.H2`, by aroth01) takes `z`
as a parameter. Run for `z = 11` (it uses only `a = 2 mod 4` and `a ≥ 64`), it closes from these states:

* `7 ∤ n`: members `3, 5`, excluded `7` (18 steps);
* `7 ∣ n`, `13 ∤ n`, `31 ∤ n`: members `3, 5, 7`, excluded `13, 31` (57 steps);
* `7 ∣ n`, `13 ∤ n`, `127 ∤ n`: members `3, 5, 7`, excluded `13, 127` (748 steps);
* `7 ∣ n`, `13 ∣ n`, `241 ∤ n`: members `3, 5, 7, 13`, excluded `241` (176 steps).

So `a` is bounded unless `n` has one of two configurations of simple primes, which are `H2` and `H3`.
In both the search runs along chains of simple primes whose weight `∏ (1 + 1/p)` sits just below the
balance: `3, 5, 7, 13, 103, 241, 967, 1933, 8191, ...` for `H2` (`242 = 2 * 11 ^ 2`).

* `H1`: `a` is bounded outside the two configurations. Proved by the four searches above.
* `H2`: `7`, `13` and `241` divide `n`.
* `H3`: `7`, `31` and `127` divide `n` and `13` does not.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1

-- H1: a is bounded when z = 11, a = 10 mod 12, and n has neither configuration.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 12 = 10 →
    ¬ (7 ∣ n ∧ 13 ∣ n ∧ 241 ∣ n) →
    ¬ (7 ∣ n ∧ ¬ 13 ∣ n ∧ 31 ∣ n ∧ 127 ∣ n) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when z = 11, a = 10 mod 12, and 7, 13, 241 divide n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 12 = 10 →
    7 ∣ n → 13 ∣ n → 241 ∣ n →
    padicValNat 2 n ≤ A

-- H3: a is bounded when z = 11, a = 10 mod 12, 7, 31, 127 divide n, and 13 does not.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11) →
    n.factorization 11 % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 12 = 10 →
    7 ∣ n → ¬ 13 ∣ n → 31 ∣ n → 127 ∣ n →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), fun n hn hS he h20 h28 h12 => ?_⟩
  by_cases k2 : 7 ∣ n ∧ 13 ∣ n ∧ 241 ∣ n
  · obtain ⟨h7, h13, h241⟩ := k2
    exact (hB n hn hS he h20 h28 h12 h7 h13 h241).trans (le_max_of_le_right (le_max_left B C))
  by_cases k3 : 7 ∣ n ∧ ¬ 13 ∣ n ∧ 31 ∣ n ∧ 127 ∣ n
  · obtain ⟨h7, h13, h31, h127⟩ := k3
    exact (hC n hn hS he h20 h28 h12 h7 h13 h31 h127).trans (le_max_of_le_right (le_max_right B C))
  exact (hA n hn hS he h12 k2 k3).trans (le_max_left A (max B C))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H1_R1_H2_R1
