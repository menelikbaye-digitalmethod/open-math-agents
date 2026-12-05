import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2
import Mathlib

namespace A9E396C

theorem carry_dvd {m p j : ℕ} (hm : 0 < m) (hp : p.Prime) (hj : 1 ≤ j)
    (hc : p ^ j ≤ 2 * (m % p ^ j)) : p ∣ m.centralBinom := by
  have := Fact.mk hp
  have hp1 : 1 < p := hp.one_lt
  have hjle : p ^ j ≤ 2 * m := hc.trans (Nat.mul_le_mul_left 2 (Nat.mod_le m _))
  have hjlog : j ≤ Nat.log p (2 * m) := Nat.le_log_of_pow_le hp1 hjle
  have hval := padicValNat_choose (p := p) (n := 2 * m) (k := m) (b := Nat.log p (2 * m) + 1)
    (by omega) (by omega)
  have hmem : j ∈ (Finset.Ico 1 (Nat.log p (2 * m) + 1)).filter
      (fun i => p ^ i ≤ m % p ^ i + (2 * m - m) % p ^ i) := by
    rw [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨hj, by omega⟩, ?_⟩
    have : 2 * m - m = m := by omega
    rw [this]
    omega
  have hpos : 1 ≤ padicValNat p ((2 * m).choose m) := by
    rw [hval]
    exact Finset.card_pos.mpr ⟨j, hmem⟩
  rw [Nat.centralBinom_eq_two_mul_choose]
  exact dvd_of_one_le_padicValNat hpos

theorem h1 : ∀ m p : ℕ, 0 < m → p.Prime →
    (p = 2 ∨ ∃ d ∈ Nat.digits p m, p ≤ 2 * d) → p ∣ m.centralBinom := by
  intro m p hm hp h
  rcases h with rfl | ⟨d, hd, hpd⟩
  · exact Nat.two_dvd_centralBinom_of_one_le hm
  · have hp2 : 2 ≤ p := hp.two_le
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
    have hget : (Nat.digits p m)[i] = m / p ^ i % p := by
      have := Nat.getD_digits m i hp2
      rw [List.getD_eq_getElem _ _ hi] at this
      exact this
    rw [hget] at hpd
    refine carry_dvd hm hp (j := i + 1) (by omega) ?_
    rw [Nat.mod_pow_succ, pow_succ]
    have h3 : p ^ i * p ≤ p ^ i * (2 * (m / p ^ i % p)) := Nat.mul_le_mul_left _ hpd
    nlinarith [Nat.zero_le (m % p ^ i)]

end A9E396C

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1_H2_R2_H2_R4_H1_R2.H1 := A9E396C.h1
