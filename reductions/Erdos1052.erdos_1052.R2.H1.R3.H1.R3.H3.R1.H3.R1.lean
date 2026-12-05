import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1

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
    n.factorization 2 % 2 = 1 →
    3 ∣ 2 ^ n.factorization 2 + 1 →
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
    n.factorization 2 % 4 = 2 →
    5 ∣ 2 ^ n.factorization 2 + 1 →
    R.card ≤ K

def H3 : Prop :=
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
    n.factorization 2 % 8 = 4 →
    17 ∣ 2 ^ n.factorization 2 + 1 →
    R.card ≤ K

def H4 : Prop :=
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
    R.card ≤ K

lemma exp_mod_eight (a : ℕ) :
    a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 8 = 0 := by
  have hlt : a % 8 < 8 := Nat.mod_lt a (by decide)
  have h4 : a % 4 = (a % 8) % 4 := (Nat.mod_mod_of_dvd a (by decide : 4 ∣ 8)).symm
  have h2 : a % 2 = (a % 8) % 2 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 8)).symm
  omega

lemma three_dvd_of_odd {a : ℕ} (h : a % 2 = 1) : 3 ∣ 2 ^ a + 1 := by
  have hodd : Odd a := Nat.odd_iff.mpr h
  simpa [one_pow] using hodd.nat_add_dvd_pow_add_pow 2 1

lemma five_dvd_of_two_mod_four {a : ℕ} (h : a % 4 = 2) : 5 ∣ 2 ^ a + 1 := by
  have hd : 2 ∣ a := by omega
  have hodd : Odd (a / 2) := Nat.odd_iff.mpr (by omega)
  have hdiv := hodd.nat_add_dvd_pow_add_pow (2 ^ 2) 1
  have hpow : (2 ^ 2) ^ (a / 2) = 2 ^ a := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow, one_pow] at hdiv
  simpa using hdiv

lemma seventeen_dvd_of_four_mod_eight {a : ℕ} (h : a % 8 = 4) : 17 ∣ 2 ^ a + 1 := by
  have hd : 4 ∣ a := by omega
  have hodd : Odd (a / 4) := Nat.odd_iff.mpr (by omega)
  have hdiv := hodd.nat_add_dvd_pow_add_pow (2 ^ 4) 1
  have hpow : (2 ^ 4) ^ (a / 4) = 2 ^ a := by
    rw [← pow_mul]
    congr 1
    omega
  rw [hpow, one_pow] at hdiv
  simpa using hdiv

lemma not_three_dvd_of_mod_eight {a : ℕ} (h : a % 8 = 0) : ¬ 3 ∣ 2 ^ a + 1 := by
  have hd : 2 ∣ a := by omega
  obtain ⟨k, hk⟩ := hd
  rw [Nat.dvd_iff_mod_eq_zero]
  have hpow : 2 ^ a ≡ 1 [MOD 3] := by
    rw [hk, pow_mul]
    have base : 2 ^ 2 ≡ 1 [MOD 3] := by decide
    simpa using base.pow k
  have : 2 ^ a + 1 ≡ 2 [MOD 3] := by
    have hone : (1 : ℕ) ≡ 1 [MOD 3] := by decide
    simpa using hpow.add hone
  rw [this]
  decide

lemma not_five_dvd_of_mod_eight {a : ℕ} (h : a % 8 = 0) : ¬ 5 ∣ 2 ^ a + 1 := by
  have hd : 4 ∣ a := by omega
  obtain ⟨k, hk⟩ := hd
  rw [Nat.dvd_iff_mod_eq_zero]
  have hpow : 2 ^ a ≡ 1 [MOD 5] := by
    rw [hk, pow_mul]
    have base : 2 ^ 4 ≡ 1 [MOD 5] := by decide
    simpa using base.pow k
  have : 2 ^ a + 1 ≡ 2 [MOD 5] := by
    have hone : (1 : ℕ) ≡ 1 [MOD 5] := by decide
    simpa using hpow.add hone
  rw [this]
  decide

lemma not_seventeen_dvd_of_mod_eight {a : ℕ} (h : a % 8 = 0) : ¬ 17 ∣ 2 ^ a + 1 := by
  have hd : 8 ∣ a := by omega
  obtain ⟨k, hk⟩ := hd
  rw [Nat.dvd_iff_mod_eq_zero]
  have hpow : 2 ^ a ≡ 1 [MOD 17] := by
    rw [hk, pow_mul]
    have base : 2 ^ 8 ≡ 1 [MOD 17] := by decide
    simpa using base.pow k
  have : 2 ^ a + 1 ≡ 2 [MOD 17] := by
    have hone : (1 : ℕ) ≡ 1 [MOD 17] := by decide
    simpa using hpow.add hone
  rw [this]
  decide

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1.H3 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩ ⟨K4, h4⟩
  refine ⟨max K1 (max K2 (max K3 K4)), ?_⟩
  intro n hup
  dsimp only
  intro hSc hv hsum heven hthree hwt hdiv hsub h9
  have hK1 : K1 ≤ max K1 (max K2 (max K3 K4)) := Nat.le_max_left _ _
  have hK2 : K2 ≤ max K1 (max K2 (max K3 K4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hK3 : K3 ≤ max K1 (max K2 (max K3 K4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hK4 : K4 ≤ max K1 (max K2 (max K3 K4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases exp_mod_eight (n.factorization 2) with hcong | hcong | hcong | hcong
  · have hseed : 3 ∣ 2 ^ n.factorization 2 + 1 := three_dvd_of_odd hcong
    exact (h1 n hup hSc hv hsum heven hthree hwt hdiv hsub h9 hcong hseed).trans hK1
  · have hseed : 5 ∣ 2 ^ n.factorization 2 + 1 := five_dvd_of_two_mod_four hcong
    exact (h2 n hup hSc hv hsum heven hthree hwt hdiv hsub h9 hcong hseed).trans hK2
  · have hseed : 17 ∣ 2 ^ n.factorization 2 + 1 := seventeen_dvd_of_four_mod_eight hcong
    exact (h3 n hup hSc hv hsum heven hthree hwt hdiv hsub h9 hcong hseed).trans hK3
  · have h3not : ¬ 3 ∣ 2 ^ n.factorization 2 + 1 := not_three_dvd_of_mod_eight hcong
    have h5not : ¬ 5 ∣ 2 ^ n.factorization 2 + 1 := not_five_dvd_of_mod_eight hcong
    have h17not : ¬ 17 ∣ 2 ^ n.factorization 2 + 1 := not_seventeen_dvd_of_mod_eight hcong
    exact (h4 n hup hSc hv hsum heven hthree hwt hdiv hsub h9 hcong h3not h5not h17not).trans hK4

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H1_R3_H3_R1_H3_R1
