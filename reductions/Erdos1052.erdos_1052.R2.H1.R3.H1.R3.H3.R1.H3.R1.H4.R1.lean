import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1
import Mathlib.Data.Nat.ModEq

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H4_R1

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9 ≤ 2 ^ n.factorization 2 + 1 →
    n.factorization 2 % 8 = 0 →
    ¬ 3 ∣ 2 ^ n.factorization 2 + 1 →
    ¬ 5 ∣ 2 ^ n.factorization 2 + 1 →
    ¬ 17 ∣ 2 ^ n.factorization 2 + 1 →
    n.factorization 2 % 16 = 8 →
    257 ∣ 2 ^ n.factorization 2 + 1 →
    R.card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ S.card →
    1 ≤ n.factorization 2 →
    n.factorization 2 + 1 =
      ∑ p ∈ n.primeFactors.erase 2, (1 + p ^ n.factorization p).factorization 2 →
    (∀ q ∈ R, Even (n.factorization q) → (1 + q ^ n.factorization q).factorization 2 = 1) →
    (∀ p ∈ S, p % 4 = 3 → 2 ≤ (1 + p).factorization 2) →
    (S.filter (fun p => p % 4 = 3)).card + S.card + R.card ≤ n.factorization 2 + 1 →
    2 ^ n.factorization 2 + 1 ∣ n / 2 ^ n.factorization 2 →
    (2 ^ n.factorization 2 + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    9 ≤ 2 ^ n.factorization 2 + 1 →
    n.factorization 2 % 8 = 0 →
    ¬ 3 ∣ 2 ^ n.factorization 2 + 1 →
    ¬ 5 ∣ 2 ^ n.factorization 2 + 1 →
    ¬ 17 ∣ 2 ^ n.factorization 2 + 1 →
    n.factorization 2 % 16 = 0 →
    ¬ 257 ∣ 2 ^ n.factorization 2 + 1 →
    R.card ≤ K

lemma exp_mod_sixteen (a : ℕ) (h : a % 8 = 0) : a % 16 = 0 ∨ a % 16 = 8 := by
  omega

lemma two_fifty_seven_dvd_of_eight_mod_sixteen {a : ℕ} (h : a % 16 = 8) : 257 ∣ 2 ^ a + 1 := by
  have hd : 8 ∣ a := by omega
  have hodd : Odd (a / 8) := Nat.odd_iff.mpr (by omega)
  have hdiv := hodd.nat_add_dvd_pow_add_pow (2 ^ 8) 1
  have hpow : (2 ^ 8) ^ (a / 8) = 2 ^ a := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow, one_pow] at hdiv
  simpa using hdiv

lemma not_two_fifty_seven_dvd_of_zero_mod_sixteen {a : ℕ} (h : a % 16 = 0) : ¬ 257 ∣ 2 ^ a + 1 := by
  have hd : 16 ∣ a := by omega
  obtain ⟨k, hk⟩ := hd
  rw [Nat.dvd_iff_mod_eq_zero]
  have hpow : 2 ^ a ≡ 1 [MOD 257] := by
    rw [hk, pow_mul]
    have base : 2 ^ 16 ≡ 1 [MOD 257] := by
      have h8 : 2 ^ 8 ≡ 256 [MOD 257] := by decide
      have : 2 ^ 16 ≡ 256 ^ 2 [MOD 257] := by
        simpa [pow_mul] using (h8.pow 2)
      simpa using this.trans (by decide : (256 : ℕ) ^ 2 ≡ 1 [MOD 257])
    simpa using base.pow k
  have : 2 ^ a + 1 ≡ 2 [MOD 257] := by
    have hone : (1 : ℕ) ≡ 1 [MOD 257] := by decide
    simpa using hpow.add hone
  rw [this]
  decide

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1.H4 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max K1 K2, ?_⟩
  intro n hup
  dsimp only
  intro hSc hv hsum heven hthree hwt hdiv hsub h9 hmod8 h3not h5not h17not
  have hK1 : K1 ≤ max K1 K2 := Nat.le_max_left _ _
  have hK2 : K2 ≤ max K1 K2 := Nat.le_max_right _ _
  rcases exp_mod_sixteen (n.factorization 2) hmod8 with hcong | hcong
  · have hseed : ¬ 257 ∣ 2 ^ n.factorization 2 + 1 := not_two_fifty_seven_dvd_of_zero_mod_sixteen hcong
    exact (h2 n hup hSc hv hsum heven hthree hwt hdiv hsub h9 hmod8 h3not h5not h17not hcong hseed).trans hK2
  · have hseed : 257 ∣ 2 ^ n.factorization 2 + 1 := two_fifty_seven_dvd_of_eight_mod_sixteen hcong
    exact (h1 n hup hSc hv hsum heven hthree hwt hdiv hsub h9 hmod8 h3not h5not h17not hcong hseed).trans hK1

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1_H4_R1