import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R3.H2.R2.H3.R1.H2.R1
-- Credit: @futurum-dev

/-! If p^j | n + 1 then n = p^j (t - 1) + (p^j - 1), so floor(2n / p^j) - 2 floor(n / p^j) = 1. This holds for
j = 1..a, and a <= n keeps these j inside the range of summation. -/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R2_H3_R1_H2_R1.H1 := by
  intro p a n hp hn hdvd
  have hp2 := hp.two_le
  have hpa : a < p ^ a := by
    first
      | exact Nat.lt_pow_self hp2
      | exact Nat.lt_pow_self a p hp2
      | exact Nat.lt_pow_self hp2 a
  have hle : p ^ a ≤ n + 1 := Nat.le_of_dvd (by omega) hdvd
  have hsub : Finset.Icc 1 a ⊆ Finset.Ico 1 (2 * n + 1) := by
    intro j hj
    obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
    exact Finset.mem_Ico.mpr ⟨hj1, by omega⟩
  have hterm : ∀ j ∈ Finset.Icc 1 a, 1 ≤ (2 * n) / p ^ j - 2 * (n / p ^ j) := by
    intro j hj
    obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
    have hdj : p ^ j ∣ n + 1 := (pow_dvd_pow p hja).trans hdvd
    obtain ⟨t, ht⟩ := hdj
    have hE2 : 2 ≤ p ^ j := by
      calc 2 ≤ p := hp2
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ j := Nat.pow_le_pow_right (by omega) hj1
    obtain ⟨E, hEdef⟩ : ∃ E, E = p ^ j := ⟨_, rfl⟩
    rw [← hEdef] at ht hE2 ⊢
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h2 : n + 1 = E * t' + E := by rw [ht, mul_add, mul_one]
    have hnE : n = E * t' + (E - 1) := by omega
    have h2n : 2 * n = E * (2 * t' + 1) + (E - 2) := by
      have h3 : E * (2 * t' + 1) = 2 * (E * t') + E := by ring
      omega
    have hdiv : n / E = t' := by
      rw [hnE, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    have hdiv2 : 2 * n / E = 2 * t' + 1 := by
      rw [h2n, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), add_zero]
    rw [hdiv, hdiv2]
    omega
  calc a = ∑ j ∈ Finset.Icc 1 a, 1 := by simp
    _ ≤ ∑ j ∈ Finset.Icc 1 a, ((2 * n) / p ^ j - 2 * (n / p ^ j)) := Finset.sum_le_sum hterm
    _ ≤ _ := Finset.sum_le_sum_of_subset hsub
