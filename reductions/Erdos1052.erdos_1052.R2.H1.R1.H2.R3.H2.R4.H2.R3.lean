import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ 4 →
    n = 6 ∨ n = 60 ∨ n = 90

def H2 : Prop :=
  ∀ q : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → 5 ≤ n.primeFactors.card →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → q.Prime → q ∣ c → n.factorization q ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4.H2 := by
  intro hwall hcore q
  obtain ⟨K, hK⟩ := hcore q
  refine ⟨max K 90, ?_⟩
  intro n hn S R c hS hq hqc
  by_cases hw : n.primeFactors.card ≤ 4
  · have hsmall := hwall n hn hw
    have hfac_le : n.factorization q ≤ n := by
      have hd := Nat.ordProj_dvd n q
      have hle := Nat.le_of_dvd hn.2 hd
      have hlt := Nat.lt_pow_self (n := n.factorization q) hq.one_lt
      omega
    rcases hsmall with rfl | rfl | rfl <;> exact le_trans (by omega) (le_max_right K 90)
  · exact (hK n hn (by omega) hS hq hqc).trans (le_max_left K 90)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R3_H2_R4_H2_R3
