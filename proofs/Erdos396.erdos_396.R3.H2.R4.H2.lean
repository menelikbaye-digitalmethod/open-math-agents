import OMAReductions.R_Erdos396_erdos_396_R3_H2_R4

/-! The residue modulo p identifies the unique divisible term. The mixed-radix remainder identity
then lifts each cofactor carry. -/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R4.H2 := by
  intro k n p i hp hkp hik hkn hdvd v m
  have : Fact p.Prime := ⟨hp⟩
  have residue {l : ℕ} (hl : l ≤ k) (hd : p ∣ n - l) : n % p = l := by
    have hmod : n % p = l % p := ((Nat.modEq_iff_dvd' (by omega : l ≤ n)).2 hd).symm
    exact hmod.trans (Nat.mod_eq_of_lt (by omega))
  constructor
  · apply sum_eq_single i
    · intro l hl hli
      apply padicValNat.eq_zero_of_not_dvd
      intro hd
      exact hli ((residue (Nat.le_of_lt_succ (mem_range.mp hl)) hd).symm.trans (residue hik hdvd))
    · exact fun h => (h (mem_range.mpr (by omega))).elim
  · have hv : 1 ≤ v := one_le_padicValNat_of_dvd (by omega) hdvd
    have hi : i < p ^ v := (show i < p by omega).trans_le
      (by simpa only [pow_one] using Nat.pow_le_pow_right hp.pos hv)
    have hm : p ^ v * m = n - i := Nat.mul_div_cancel' pow_padicValNat_dvd
    have hn : n = p ^ v * m + i := by omega
    have hdiv : n / p ^ v = m := by
      rw [hn, Nat.mul_add_div (pow_pos hp.pos _), Nat.div_eq_of_lt hi, add_zero]
    apply card_le_card_of_injOn (v + ·)
    · intro j hj
      simp only [mem_coe, mem_filter, mem_Ico] at hj ⊢
      have hc : p ^ (v + j) ≤ 2 * (n % p ^ (v + j)) := by
        rw [pow_add, Nat.mod_mul, hdiv]
        have h := Nat.mul_le_mul_left (p ^ v) hj.2
        rw [mul_left_comm] at h
        exact h.trans (Nat.mul_le_mul_left 2 (Nat.le_add_left _ _))
      have hsize : v + j < p ^ (v + j) := Nat.lt_pow_self hp.one_lt
      have hrem := Nat.mod_le n (p ^ (v + j))
      exact ⟨⟨by omega, by omega⟩, hc⟩
    · intro j _ l _ h
      exact Nat.add_left_cancel h
