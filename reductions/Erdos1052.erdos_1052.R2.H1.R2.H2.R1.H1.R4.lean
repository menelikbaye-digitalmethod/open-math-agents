import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 1 →
    3 ≤ padicValNat 2 (p - 1) →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 3 →
    padicValNat 2 (p - 1) = 1 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

def H3 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 5 →
    padicValNat 2 (p - 1) = 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

def H4 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
    p % 8 = 7 →
    padicValNat 2 (p - 1) = 1 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card ≤ K

lemma odd_prime_mod_eight {p : ℕ} (hp : p.Prime) (hodd : p ≠ 2) :
    p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by
  have hlt : p % 8 < 8 := Nat.mod_lt p (by decide)
  have h2 : p % 2 = (p % 8) % 2 := (Nat.mod_mod_of_dvd p (by decide : 2 ∣ 8)).symm
  have hone : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hodd
  omega

lemma v2_window {n k : ℕ} (hn : n ≠ 0) (hdvd : 2 ^ k ∣ n) (hnot : ¬ 2 ^ (k + 1) ∣ n) :
    padicValNat 2 n = k := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hle : k ≤ padicValNat 2 n := (padicValNat_dvd_iff_le hn).mp hdvd
  have hlt : padicValNat 2 n < k + 1 := by
    by_contra hge
    exact hnot ((padicValNat_dvd_iff_le hn).mpr (by omega))
  omega

lemma v2_one_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 1) :
    3 ≤ padicValNat 2 (p - 1) := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  have h8 : 2 ^ 3 ∣ p - 1 := by omega
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hn).mp h8

lemma v2_three_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 3) :
    padicValNat 2 (p - 1) = 1 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma v2_five_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 5) :
    padicValNat 2 (p - 1) = 2 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

lemma v2_seven_mod_eight {p : ℕ} (hp : p.Prime) (h : p % 8 = 7) :
    padicValNat 2 (p - 1) = 1 := by
  have hn : p - 1 ≠ 0 := by
    have : 2 ≤ p := hp.two_le
    omega
  have hdiv : p = 8 * (p / 8) + p % 8 := (Nat.div_add_mod p 8).symm
  exact v2_window hn (by omega) (by omega)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H1 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩ ⟨K3, h3⟩ ⟨K4, h4⟩
  refine ⟨max K1 (max K2 (max K3 K4)), ?_⟩
  intro n hn hcard p hp hodd
  have hK1 : K1 ≤ max K1 (max K2 (max K3 K4)) := Nat.le_max_left _ _
  have hK2 : K2 ≤ max K1 (max K2 (max K3 K4)) :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  have hK3 : K3 ≤ max K1 (max K2 (max K3 K4)) :=
    (Nat.le_max_left _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  have hK4 : K4 ≤ max K1 (max K2 (max K3 K4)) :=
    (Nat.le_max_right _ _).trans ((Nat.le_max_right _ _).trans (Nat.le_max_right _ _))
  rcases odd_prime_mod_eight hp hodd with hcong | hcong | hcong | hcong
  · exact (h1 n hn hcard p hp hodd hcong (v2_one_mod_eight hp hcong)).trans hK1
  · exact (h2 n hn hcard p hp hodd hcong (v2_three_mod_eight hp hcong)).trans hK2
  · exact (h3 n hn hcard p hp hodd hcong (v2_five_mod_eight hp hcong)).trans hK3
  · exact (h4 n hn hcard p hp hodd hcong (v2_seven_mod_eight hp hcong)).trans hK4

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R4
