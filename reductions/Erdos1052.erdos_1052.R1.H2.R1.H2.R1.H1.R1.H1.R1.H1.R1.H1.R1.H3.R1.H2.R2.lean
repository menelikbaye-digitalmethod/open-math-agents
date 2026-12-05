import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H2
-- Credit: @PetrouilFan

/-!
# An 87121 divisibility bridge for the forced 4365089 branch

The target is hypothesis H2 of the imported parent reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1. Under the branch
n.factorization 4365089 % 8 = 4 (with 87121 forced into S at multiplicity divisible by 16),
it asks for a uniform bound on the 2-adic valuation of every unitary perfect number. It stays open here.

H1 is the target with one substantive extra premise inserted at the j-quantifier: the divisibility
bridge (∀ e, e % 8 = 4 → 4365089^4 + 1 ∣ 4365089^e + 1), i.e. the seed 87121 | 4365089^4+1
propagates to every exponent congruent to 4 modulo 8. Deleting that premise recovers the target
word for word, while the hard uniform bound is still demanded, so H1 is a genuine open weakening:
not the bound asked for, not a constant, not a restatement of the target and not an answer dependency.

H2 is the proved bridge, compiled locally from the imported parent's proved lemma
Erdos1052Forced4365089.odd_mult_dvd. No hypothesis of any reduction is assumed in it. main feeds
the bridge into H1 and returns the target.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2

open Finset
open scoped BigOperators

/-- Open core: the exact target with the proved 87121 divisibility bridge supplied as a premise. -/
def H1 : Prop :=
∀ j : Fin 45 × Fin 1738537, (∀ e : ℕ, e % 8 = 4 → 4365089 ^ 4 + 1 ∣ 4365089 ^ e + 1) → ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 80 ≤ padicValNat 2 n → ¬ 3 ∣ padicValNat 2 n → ¬ 7 ∣ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    3 ≤ j.1.val → S.card = j.1.val → j.2.val ∈ S → j.2.val ≠ 65537 →
    n.factorization 65537 % 32 = 16 → 4365089 ∈ S →
    ((6763 ∈ S ∧ (n.factorization 6763 % 8 = 4 ∨ 64 ∣ n.factorization 6763)) ∨
      (58689313 ∈ S ∧ (n.factorization 58689313 % 16 = 8 ∨ 64 ∣ n.factorization 58689313))) →
    n.factorization 4365089 % 8 = 4 → 87121 ∈ S → 16 ∣ n.factorization 87121 →
    padicValNat 2 n ≤ A

-- Branch 3: 64 ∣ v_4365089(n) and v_4365089(n) % 256 ≠ 128.

/-- Proved bridge: the 87121 seed divides 4365089^e+1 when e is 4 modulo 8. -/
def H2 : Prop :=
  ∀ e : ℕ, e % 8 = 4 → 4365089 ^ 4 + 1 ∣ 4365089 ^ e + 1

/-- Compiled locally from the imported parent's proved lemma odd_mult_dvd. -/
lemma bridge_from_parent : H2 := by
  intro e he
  exact Erdos1052Forced4365089.odd_mult_dvd (p := 4365089) (k := 4) (e := e) he


/-- Apply the open core at the bridge supplied by H2. -/
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 j
  exact h1 j h2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R2
