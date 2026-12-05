import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.ModEq

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 4 →
    padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 32 ≠ 16 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) →
      n.factorization 3 % (r - 1) ≠ (r - 1) / 2) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 2 = 1 →
    3 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 4 →
    padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 32 ≠ 16 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) →
      n.factorization 3 % (r - 1) ≠ (r - 1) / 2) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 4 = 2 →
    5 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 4 →
    padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 32 ≠ 16 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) →
      n.factorization 3 % (r - 1) ≠ (r - 1) / 2) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 4 →
    17 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 8 = 4 →
    padicValNat 2 n % 12 ≠ 6 →
    padicValNat 2 n % 32 ≠ 16 →
    padicValNat 2 n % 4096 ≠ 2048 →
    (∀ r : ℕ, r.Prime → r % 7 = 6 → (r % 8 = 3 ∨ r % 8 = 5) →
      padicValNat 2 n % (r - 1) ≠ (r - 1) / 2) →
    (∀ r : ℕ, r.Prime → r ≠ 41 → r % 7 = 6 → (r % 12 = 5 ∨ r % 12 = 7) →
      n.factorization 3 % (r - 1) ≠ (r - 1) / 2) →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 8 = 0 →
    ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    ¬ 5 ∣ 2 ^ padicValNat 2 n + 1 →
    ¬ 17 ∣ 2 ^ padicValNat 2 n + 1 →
    padicValNat 2 n ≤ A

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

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hup honly he800 he8 h12 h32 h4096 hr8 hr12 hdE hdA1 hdA2
  have hK1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hK2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hK3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hK4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases exp_mod_eight (padicValNat 2 n) with hcong | hcong | hcong | hcong
  · exact (h1 n hup honly he800 he8 h12 h32 h4096 hr8 hr12 hdE hdA1 hdA2 hcong
      (three_dvd_of_odd hcong)).trans hK1
  · exact (h2 n hup honly he800 he8 h12 h32 h4096 hr8 hr12 hdE hdA1 hdA2 hcong
      (five_dvd_of_two_mod_four hcong)).trans hK2
  · exact (h3 n hup honly he800 he8 h12 h32 h4096 hr8 hr12 hdE hdA1 hdA2 hcong
      (seventeen_dvd_of_four_mod_eight hcong)).trans hK3
  · exact (h4 n hup honly he800 he8 h12 h32 h4096 hr8 hr12 hdE hdA1 hdA2 hcong
      (not_three_dvd_of_mod_eight hcong) (not_five_dvd_of_mod_eight hcong)
      (not_seventeen_dvd_of_mod_eight hcong)).trans hK4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R2
