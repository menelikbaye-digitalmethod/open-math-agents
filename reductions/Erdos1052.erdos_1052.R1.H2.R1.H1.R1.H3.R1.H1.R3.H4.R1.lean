import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3

/-! Simultaneous exponent congruences force repeated prime divisors in the two-payer case.
Credit: @ryansolves. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1
open Finset

/-- Common binary and ternary factors from the class five modulo twenty-four repeat in n. -/
def H1 : Prop :=
  ∀ n p : ℕ, Erdos1052.IsUnitaryPerfect n → 3 ∣ n → p.Prime → p % 24 = 5 →
    padicValNat 2 n % 4 = 2 → n.factorization 3 % 4 = 2 →
    p / 4 ∣ padicValNat 2 n / 2 → p / 4 ∣ n.factorization 3 / 2 → p ^ 2 ∣ n

/-- Bound only the candidates surviving every finite collision count and the two-prime exclusion. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    3 ∈ S → 2 ≤ n.factorization 3 →
    (n.factorization 3 % 4 = 2 → 5 ∣ n) → (n.factorization 3 % 8 = 4 → 41 ∣ n) →
    (n.factorization 3 % 16 = 8 → 17 ∣ n ∧ 193 ∣ n) →
    (n.factorization 3 % 6 = 3 → 7 ∣ n) → (n.factorization 3 % 10 = 5 → 61 ∣ n) →
    (n.factorization 3 % 14 = 7 → 547 ∣ n) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ q ∈ n.primeFactors, q ≠ 2 ∧ q ≠ z ∧ z ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n % 2 = 0 → 2 ≤ padicValNat 2 n →
    (∃ c ∈ n.primeFactors, c ≠ 2 ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1) →
    (padicValNat 2 n % 4 = 2 → 5 ∣ n) → (padicValNat 2 n % 8 = 4 → 17 ∣ n) →
    (padicValNat 2 n % 16 = 8 → 257 ∣ n) → (padicValNat 2 n % 32 = 16 → 65537 ∣ n) →
    (∃ q1 ∈ n.primeFactors, ∃ q2 ∈ n.primeFactors, q1 ≠ q2 ∧ q1 ≠ 2 ∧ q2 ≠ 2 ∧
      q1 % 3 = 2 ∧ q2 % 3 = 2 ∧ n.factorization q1 % 2 = 1 ∧ n.factorization q2 % 2 = 1 ∧
      q1 % 9 ≠ 8 ∧ q2 % 9 ≠ 8 ∧ ¬ 3 ∣ n.factorization q1 ∧ ¬ 3 ∣ n.factorization q2) →
    (padicValNat 2 n % 4 = 2 → n.factorization 3 % 4 = 2 →
        ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 24 = 5 ∧
          p / 4 ∣ padicValNat 2 n / 2 ∧ p / 4 ∣ n.factorization 3 / 2) → T.card + 1 ≤ S.card) →
    (S.card ≤ 2 → ¬ (padicValNat 2 n % 28 = 14 ∧ n.factorization 3 % 28 = 14)) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3.H4 := by
  rintro force ⟨A,bound⟩
  refine ⟨A,?_⟩
  intro n hn S spec sc nonadm m3 ge t4 t8 t16 t6 t10 t14 source even ge2 ex b4 b8 b16 b32 payers
  have three : 3∣n := (by decide : 3∣3^2).trans ((spec 3).mp m3).2.2
  have count : (padicValNat 2 n % 4 = 2 → n.factorization 3 % 4 = 2 →
        ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime ∧ p % 24 = 5 ∧
          p / 4 ∣ padicValNat 2 n / 2 ∧ p / 4 ∣ n.factorization 3 / 2) → T.card + 1 ≤ S.card) := by
    intro a4 e4 T data
    have sub : insert 3 T ⊆ S := by
      intro p mem
      rcases Finset.mem_insert.mp mem with rfl|mem
      · exact m3
      obtain ⟨pp,res,da,de⟩:=data p mem
      exact (spec p).mpr ⟨pp,by omega,force n p hn three pp res a4 e4 da de⟩
    have apart : 3∉T := by intro m; have z:=(data 3 m).2.1; norm_num at z
    simpa [Finset.card_insert_of_notMem apart] using Finset.card_le_card sub
  apply bound n hn S spec sc nonadm m3 ge t4 t8 t16 t6 t10 t14 source even ge2 ex b4 b8 b16 b32 payers count
  rintro size ⟨a,e⟩
  have bad := count (by omega) (by omega) ({5,29} : Finset ℕ) (by
    intro p m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl <;> norm_num <;> omega)
  norm_num at bad
  omega
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R3_H4_R1
