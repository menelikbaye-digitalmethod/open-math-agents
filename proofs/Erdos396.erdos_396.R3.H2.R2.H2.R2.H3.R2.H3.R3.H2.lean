import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R2.H3.R2.H3.R3.H2: the hypothesis is the same as that of step Erdos396.erdos_396.R3.H2.R2.H2.R3.H3.R3.H3.R3.H2; its proof, adapted.

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hdvd
  have hsub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hj.2).trans hdvd
    rcases hdj with ⟨q, hq⟩
    have hpj2 : 2 ≤ p ^ j := by
      have h1 : p ≤ p ^ j := by simpa using Nat.pow_le_pow_right hp.pos hj.1
      exact le_trans hp.two_le h1
    have hq1 : 1 ≤ q := by
      rcases Nat.eq_zero_or_pos q with rfl | hqp
      · simp at hq
      · omega
    have hmod : n % p ^ j = p ^ j - 1 := by
      have hn' : n = p ^ j * (q - 1) + (p ^ j - 1) := by
        have : p ^ j * q = p ^ j * (q - 1) + p ^ j := by
          cases q with
          | zero => omega
          | succ q' => simp [Nat.mul_succ]
        omega
      have hlt_pj : p ^ j - 1 < p ^ j := by omega
      conv_lhs => rw [hn']
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_pj]
    have hcarry : p ^ j ≤ 2 * (n % p ^ j) := by rw [hmod]; omega
    have hle2n : p ^ j ≤ 2 * n := by
      have := Nat.mod_le n (p ^ j)
      omega
    have hlog : j ≤ Nat.log p (2 * n) := Nat.le_log_of_pow_le hp.one_lt hle2n
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj.1, hlog⟩, hcarry⟩
  have hcard := Finset.card_le_card hsub
  simpa [Nat.card_Icc] using hcard
