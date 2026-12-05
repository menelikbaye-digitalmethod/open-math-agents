import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1
import Mathlib.NumberTheory.Fermat

-- Reduction Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1.R2 of step Erdos1052.erdos_1052.R3.H2.R14.H3.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2

private lemma shifted_power_congruence {b e q : ℕ} (hq : q.Prime)
    (hq2 : q ≠ 2) (hd : q ∣ b ^ e + 1) :
    2 ^ (padicValNat 2 e + 1) ∣ q - 1 := by
  obtain ⟨m, hm⟩ : 2 ^ padicValNat 2 e ∣ e := pow_padicValNat_dvd
  rw [hm, Nat.mul_comm _ m, pow_mul] at hd
  obtain ⟨k, hk⟩ := Nat.pow_pow_add_primeFactors_one_lt hq hq2 hd
  exact ⟨k, by rw [hk, Nat.add_sub_cancel, Nat.mul_comm]⟩

/-- Fixed-support finiteness for unitary perfect numbers (Subbarao and Warren). -/
def H1 : Prop :=
  ∀ k : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ k}.Finite

/-- Bound the number of prime factors in the even supplier case, with the
dyadic congruence classes of both shifted powers available. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n P r : ℕ, Erdos1052.IsUnitaryPerfect n →
    let a := padicValNat 2 n
    P ∈ n.primeFactors → 5 ≤ P → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → 3 ≤ r → r < P →
    2 ≤ n.factorization r → Even (n.factorization r) →
    P ∣ 1 + r ^ n.factorization r → P % 4 = 1 → 2 * P ≤ 1 + r ^ n.factorization r →
    1 ≤ a → 2 ^ a + 1 ∣ n → (∀ c : ℕ, 1 + P ≠ 2 ^ c) →
    (∀ q : ℕ, q.Prime → q ∣ 1 + P ^ n.factorization P → q ∈ n.primeFactors ∧ q < P) →
    (∃ q ∈ n.primeFactors, 3 ≤ q ∧ q < P ∧ q ∣ 1 + P ^ n.factorization P) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 2 ^ a + 1 →
      2 ^ (padicValNat 2 a + 1) ∣ q - 1) →
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + r ^ n.factorization r →
      2 ^ (padicValNat 2 (n.factorization r) + 1) ∣ q - 1) →
    n.primeFactors.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1.H1 := by
  rintro finiteSupport ⟨K, count⟩
  obtain ⟨F, hF⟩ := (finiteSupport K).exists_finset
  refine ⟨F.sup (padicValNat 2), fun n P r hn hP hP5 hmax hr hr3 hrP he hev
    hdiv hmod hsize ha hseed hshift hsmooth hdesc => ?_⟩
  apply Finset.le_sup (f := padicValNat 2)
  apply (hF n).mpr
  refine ⟨hn, count n P r hn hP hP5 hmax hr hr3 hrP he hev hdiv hmod hsize
    ha hseed hshift hsmooth hdesc ?_ ?_⟩
  · intro q hq hq2 hd
    exact shifted_power_congruence hq hq2 hd
  · intro q hq hq2 hd
    exact shifted_power_congruence hq hq2 (b := r) (by simpa only [Nat.add_comm] using hd)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R1_H1_R2
