import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2_H1_R1
import Mathlib

/-!
A Mersenne prime `p` (so `1 + p = 2 ^ m`) dividing `2 ^ a + 1` must be `3`.

Since `2 ^ m ≡ 1 [MOD p]`, reducing `a` modulo `m` gives `p ∣ 2 ^ (a % m) + 1`.
For `m ≥ 3` this number is positive and at most `2 ^ (m - 1) + 1 < 2 ^ m - 1 = p`,
a contradiction; and `m = 2` is exactly `p = 3`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R7_H1_R2_H1_R1.H1 := by
  intro p a hp h hd
  have hpow : 1 + p = 2 ^ ((1+p).factorization 2) := by
    have := Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    rw [h, mul_one] at this
    exact this.symm
  generalize (1+p).factorization 2 = m at hpow
  have h2 := hp.two_le
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := by
    rcases m with _ | _ | k
    · simp at hpow; omega
    · simp at hpow; omega
    · exact ⟨k, rfl⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num at hpow; omega
  exfalso
  have hmod : 2 ^ (k+2) ≡ 1 [MOD p] := by
    rw [← hpow]
    unfold Nat.ModEq
    simp
  have hcong : 2 ^ a + 1 ≡ 2 ^ (a % (k+2)) + 1 [MOD p] := by
    refine Nat.ModEq.add_right 1 ?_
    conv_lhs => rw [← Nat.div_add_mod a (k+2), pow_add, pow_mul]
    have := (hmod.pow (a / (k+2))).mul_right (2 ^ (a % (k+2)))
    simpa using this
  have hd' : p ∣ 2 ^ (a % (k+2)) + 1 := (hcong.dvd_iff dvd_rfl).mp hd
  have hle := Nat.le_of_dvd (by positivity) hd'
  have hr : a % (k+2) ≤ k + 1 := by have := Nat.mod_lt a (show 0 < k+2 by omega); omega
  have h1 : 2 ^ (a % (k+2)) ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by norm_num) hr
  have h3 : 4 ≤ 2 ^ (k+1) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have : 2 ^ (k+2) = 2 * 2 ^ (k+1) := by ring
  omega
