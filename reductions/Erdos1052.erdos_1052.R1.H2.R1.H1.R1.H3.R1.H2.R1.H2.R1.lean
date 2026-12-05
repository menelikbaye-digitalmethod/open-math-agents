import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib.Data.Nat.ModEq

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    padicValNat 2 n % 8 = 1 →
    2 ^ padicValNat 2 n ≡ 2 [MOD 17] →
    ∀ r ∈ S, r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p k : ℕ, p.Prime → p % 3 = 2 → orderOf (-2 : ZMod r) = p ^ k → p ^ k ≤ B

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    padicValNat 2 n % 8 = 3 →
    2 ^ padicValNat 2 n ≡ 8 [MOD 17] →
    ∀ r ∈ S, r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p k : ℕ, p.Prime → p % 3 = 2 → orderOf (-2 : ZMod r) = p ^ k → p ^ k ≤ B

def H3 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    padicValNat 2 n % 8 = 5 →
    2 ^ padicValNat 2 n ≡ 15 [MOD 17] →
    ∀ r ∈ S, r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p k : ℕ, p.Prime → p % 3 = 2 → orderOf (-2 : ZMod r) = p ^ k → p ^ k ≤ B

def H4 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 1 →
    padicValNat 2 n % 8 = 7 →
    2 ^ padicValNat 2 n ≡ 9 [MOD 17] →
    ∀ r ∈ S, r % 3 = 2 → r ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p k : ℕ, p.Prime → p % 3 = 2 → orderOf (-2 : ZMod r) = p ^ k → p ^ k ≤ B

lemma residues_mod_eight_odd {a : ℕ} (h : a % 2 = 1) :
    a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by
  have hlt : a % 8 < 8 := Nat.mod_lt a (by decide)
  have h2 : a % 2 = (a % 8) % 2 := (Nat.mod_mod_of_dvd a (by decide : 2 ∣ 8)).symm
  omega

lemma two_pow_residue {a r : ℕ} (hr : r < 8) (h : a % 8 = r) :
    2 ^ a ≡ 2 ^ r [MOD 17] := by
  have hdiv : 8 * (a / 8) + a % 8 = a := Nat.div_add_mod a 8
  have hsum : a = 8 * (a / 8) + r := by omega
  rw [hsum, pow_add, pow_mul]
  have base : 2 ^ 8 ≡ 1 [MOD 17] := by decide
  have hpow : (2 ^ 8) ^ (a / 8) ≡ 1 [MOD 17] := by
    simpa [one_pow] using base.pow (a / 8)
  have hone : (1 : ℕ) * 2 ^ r ≡ 2 ^ r [MOD 17] := by
    simpa [one_mul] using Nat.ModEq.refl (2 ^ r)
  exact (hpow.mul (Nat.ModEq.refl (2 ^ r))).trans hone

lemma pow_mod_one {a : ℕ} (h : a % 8 = 1) : 2 ^ a ≡ 2 [MOD 17] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

lemma pow_mod_three {a : ℕ} (h : a % 8 = 3) : 2 ^ a ≡ 8 [MOD 17] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

lemma pow_mod_five {a : ℕ} (h : a % 8 = 5) : 2 ^ a ≡ 15 [MOD 17] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

lemma pow_mod_seven {a : ℕ} (h : a % 8 = 7) : 2 ^ a ≡ 9 [MOD 17] := by
  exact (two_pow_residue (by decide) h).trans (by decide)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
  rintro ⟨B1, h1⟩ ⟨B2, h2⟩ ⟨B3, h3k⟩ ⟨B4, h4⟩
  refine ⟨max B1 (max B2 (max B3 B4)), ?_⟩
  intro n hn S hS hcard hbad h3 ha
  have hK1 : B1 ≤ max B1 (max B2 (max B3 B4)) := Nat.le_max_left _ _
  have hK2 : B2 ≤ max B1 (max B2 (max B3 B4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hK3 : B3 ≤ max B1 (max B2 (max B3 B4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hK4 : B4 ≤ max B1 (max B2 (max B3 B4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases residues_mod_eight_odd ha with hcong | hcong | hcong | hcong
  · intro r hmem hr3 hrdvd p k hp hp3 hord
    exact (h1 n hn S hS hcard hbad h3 ha hcong (pow_mod_one hcong)
      r hmem hr3 hrdvd p k hp hp3 hord).trans hK1
  · intro r hmem hr3 hrdvd p k hp hp3 hord
    exact (h2 n hn S hS hcard hbad h3 ha hcong (pow_mod_three hcong)
      r hmem hr3 hrdvd p k hp hp3 hord).trans hK2
  · intro r hmem hr3 hrdvd p k hp hp3 hord
    exact (h3k n hn S hS hcard hbad h3 ha hcong (pow_mod_five hcong)
      r hmem hr3 hrdvd p k hp hp3 hord).trans hK3
  · intro r hmem hr3 hrdvd p k hp hp3 hord
    exact (h4 n hn S hS hcard hbad h3 ha hcong (pow_mod_seven hcong)
      r hmem hr3 hrdvd p k hp hp3 hord).trans hK4

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
