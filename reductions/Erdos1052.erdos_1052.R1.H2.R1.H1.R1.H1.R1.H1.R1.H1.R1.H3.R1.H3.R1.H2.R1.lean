import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-!
# Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H3.R1.H3.R1.H2.R1

The step: unitary perfect numbers `n = 2 ^ a * 3 ^ 5 * (simple odd primes)` with `2 ^ 44 ∣ a` (and the listed values
of `v2(a)` excluded) have `a` bounded. This reduction splits on whether `367` and `5503` divide `n`, the same split
as the odd-`a` sibling reduction `...R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1`.

Why. Each case is closed by the kernel-checked frontier search of the odd-`a` sibling proofs (PR 42246, PR 42264),
adapted to even `a`: since `3 ∤ 2 ^ a + 1` the `p + 1` of the simple primes carry exactly `3 ^ 5`, and
`2 ^ a + 1 ≡ 2 (mod 3)` has a prime factor `q ≡ 2 (mod 3)` with `2 ^ 45 ∣ q - 1`, a simple prime that takes one factor
`3` above `2 ^ 45`. The exclusions on `v2(a)` are not needed. The whole search (328760 nodes) is too long for one
file; the cases have 72907, 141538, 43095 and 78767 nodes (the second is split once more).
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1

-- H1: 367 divides n, 5503 divides n.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      367 ∣ n → 5503 ∣ n →
      padicValNat 2 n ≤ A

-- H2: 367 divides n, 5503 does not divide n.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      367 ∣ n → ¬ 5503 ∣ n →
      padicValNat 2 n ≤ A

-- H3: 367 does not divide n, 5503 divides n.
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      ¬ 367 ∣ n → 5503 ∣ n →
      padicValNat 2 n ≤ A

-- H4: 367 does not divide n, 5503 does not divide n.
def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
      n.factorization 3 = 5 → 2^44 ∣ padicValNat 2 n →
      padicValNat 2 (padicValNat 2 n) ∉
        (({48, 52, 55} : Finset ℕ) ∪
          {58, 61, 62, 63, 64, 65, 66, 71, 72, 73, 75, 77, 81, 83, 86, 88, 90}) →
      ¬ 367 ∣ n → ¬ 5503 ∣ n →
      padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max (max A1 A2) (max A3 A4), fun n h hS he hd hx => ?_⟩
  by_cases c1 : 367 ∣ n
  · by_cases c2 : 5503 ∣ n
    · exact (h1 n h hS he hd hx c1 c2).trans (le_max_of_le_left (le_max_left _ _))
    · exact (h2 n h hS he hd hx c1 c2).trans (le_max_of_le_left (le_max_right _ _))
  · by_cases c3 : 5503 ∣ n
    · exact (h3 n h hS he hd hx c1 c3).trans (le_max_of_le_right (le_max_left _ _))
    · exact (h4 n h hS he hd hx c1 c3).trans (le_max_of_le_right (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
