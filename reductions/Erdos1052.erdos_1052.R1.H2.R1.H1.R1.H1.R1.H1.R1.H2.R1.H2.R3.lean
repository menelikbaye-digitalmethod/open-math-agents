import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R3

Credit: @aroth01.

The step is: for unitary perfect numbers `n = 2 ^ a * 3 ^ 7 * (simple odd primes)` with `a` even and not divisible
by `16` (and the sieve conditions of the step), `a` is bounded. This reduction splits by the class of `a`:
* `H1`: `a = 2 mod 4`, where `5 ∣ 2 ^ a + 1`;
* `H2`: `a = 4 mod 8`, where `17 ∣ 2 ^ a + 1`;
* `H3`: `a = 8 mod 16`, where `257 ∣ 2 ^ a + 1` (and then `43 ∣ 257 + 1` and `11 ∣ 43 + 1` are simple primes of `n`).
None of the other conditions on `a` is kept.

Why this split. A prime factor of `2 ^ a + 1` is a simple prime of `n` that divides no `p + 1`. With that one extra
known prime, the exact search of the proofs of steps `...H4.R1.H2.R1.H1` and `...H2.R1.H1.R1.H2` (run by the kernel
as in the sub-steps of `...H2.R1.H1.R1.H3.R1`) closes each class: about 0.65, 2.0 and 3.4 million steps. Without the
class it does not close within 30 million steps.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3

-- H1: a = 2 mod 4 (then 5 divides 2 ^ a + 1).
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n ≤ A

-- H2: a = 4 mod 8 (then 17 divides 2 ^ a + 1).
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 8 = 4 → padicValNat 2 n ≤ A

-- H3: a = 8 mod 16 (then 257 divides 2 ^ a + 1).
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) → n.factorization 3 = 7 →
    padicValNat 2 n % 16 = 8 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩
  refine ⟨max A1 (max A2 A3), fun n h hS he _ heven h16 _ _ => ?_⟩
  have hc : padicValNat 2 n % 4 = 2 ∨ padicValNat 2 n % 8 = 4 ∨ padicValNat 2 n % 16 = 8 := by omega
  rcases hc with hc | hc | hc
  · exact (h1 n h hS he hc).trans (le_max_left _ _)
  · exact (h2 n h hS he hc).trans (le_max_of_le_right (le_max_left _ _))
  · exact (h3 n h hS he hc).trans (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R3
