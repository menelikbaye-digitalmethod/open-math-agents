import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3
import Mathlib.Data.Nat.ModEq

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 2 →
    2 ^ padicValNat 2 n ≡ 4 [MOD 257] →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 6 →
    2 ^ padicValNat 2 n ≡ 64 [MOD 257] →
    padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 10 →
    2 ^ padicValNat 2 n ≡ 253 [MOD 257] →
    padicValNat 2 n ≤ A

def H4 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=11) →
    6 ≤ n.factorization 11 → n.factorization 11 % 4 = 2 →
    padicValNat 2 n % 4 = 2 → padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 → 7 ∣ n → ¬13 ∣ n →
    12 ≤ padicValNat 2 n → 127 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p∣n ∧ n.factorization p=1 ∧ 127∣p+1 ∧ 77977≤p) →
    223 ∣ n →
    padicValNat 2 n % 16 = 14 →
    2 ^ padicValNat 2 n ≡ 193 [MOD 257] →
    padicValNat 2 n ≤ A

lemma residues_mod_sixteen {a : ℕ} (h : a % 4 = 2) :
    a % 16 = 2 ∨ a % 16 = 6 ∨ a % 16 = 10 ∨ a % 16 = 14 := by
  have hlt : a % 16 < 16 := Nat.mod_lt a (by decide)
  have h4 : a % 4 = (a % 16) % 4 := (Nat.mod_mod_of_dvd a (by decide : 4 ∣ 16)).symm
  omega

lemma two_pow_residue {a r : ℕ} (hr : r < 16) (h : a % 16 = r) :
    2 ^ a ≡ 2 ^ r [MOD 257] := by
  have hdiv : 16 * (a / 16) + a % 16 = a := Nat.div_add_mod a 16
  have hsum : a = 16 * (a / 16) + r := by omega
  rw [hsum, pow_add, pow_mul]
  have base : 2 ^ 16 ≡ 1 [MOD 257] := by decide
  have hpow : (2 ^ 16) ^ (a / 16) ≡ 1 [MOD 257] := by
    simpa [one_pow] using base.pow (a / 16)
  have hone : (1 : ℕ) * 2 ^ r ≡ 2 ^ r [MOD 257] := by
    simpa [one_mul] using Nat.ModEq.refl (2 ^ r)
  exact (hpow.mul (Nat.ModEq.refl (2 ^ r))).trans hone

lemma pow_mod_two {a : ℕ} (h : a % 16 = 2) : 2 ^ a ≡ 4 [MOD 257] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

lemma pow_mod_six {a : ℕ} (h : a % 16 = 6) : 2 ^ a ≡ 64 [MOD 257] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

lemma pow_mod_ten {a : ℕ} (h : a % 16 = 10) : 2 ^ a ≡ 253 [MOD 257] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

lemma pow_mod_fourteen {a : ℕ} (h : a % 16 = 14) : 2 ^ a ≡ 193 [MOD 257] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3.H1 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩ ⟨A3, h3⟩ ⟨A4, h4k⟩
  refine ⟨max A1 (max A2 (max A3 A4)), ?_⟩
  intro n hn hs h6 he4 h4 h20 h28 h7 h13 h12 h127 src h223
  have hK1 : A1 ≤ max A1 (max A2 (max A3 A4)) := Nat.le_max_left _ _
  have hK2 : A2 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hK3 : A3 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hK4 : A4 ≤ max A1 (max A2 (max A3 A4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases residues_mod_sixteen h4 with hcong | hcong | hcong | hcong
  · exact (h1 n hn hs h6 he4 h4 h20 h28 h7 h13 h12 h127 src h223 hcong
      (pow_mod_two hcong)).trans hK1
  · exact (h2 n hn hs h6 he4 h4 h20 h28 h7 h13 h12 h127 src h223 hcong
      (pow_mod_six hcong)).trans hK2
  · exact (h3 n hn hs h6 he4 h4 h20 h28 h7 h13 h12 h127 src h223 hcong
      (pow_mod_ten hcong)).trans hK3
  · exact (h4k n hn hs h6 he4 h4 h20 h28 h7 h13 h12 h127 src h223 hcong
      (pow_mod_fourteen hcong)).trans hK4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R3_H1_R2
