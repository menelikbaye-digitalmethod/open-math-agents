import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R2
-- Credit: @futurum-dev

/-! If p^a | n + 1 then the a lowest base-p digits of n are all p - 1, and p <= 2 (p - 1); the positions
j = 1..a lie in the range because p^(j-1) <= n. -/

namespace OMA396Dg

lemma le_log_aux {p x y : ℕ} (hp : 2 ≤ p) (h : p ^ x ≤ y) : x ≤ Nat.log p y := by
  have hy : y ≠ 0 := by
    have := pow_pos (show 0 < p by omega) x
    omega
  exact Nat.le_log_of_pow_le (by omega) h

end OMA396Dg

open OMA396Dg in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R2.H1 := by
  intro p a n hp hn hdvd
  have hp2 := hp.two_le
  have hsub : Finset.Icc 1 a ⊆ (Finset.Ico 1 (Nat.log p n + 2)).filter
      (fun j => p ≤ 2 * ((n / p ^ (j - 1)) % p)) := by
    intro j hj
    obtain ⟨hj1, hja⟩ := Finset.mem_Icc.mp hj
    obtain ⟨e, rfl⟩ : ∃ e, j = e + 1 := ⟨j - 1, by omega⟩
    have hdj : p ^ (e + 1) ∣ n + 1 := (pow_dvd_pow p hja).trans hdvd
    obtain ⟨t, ht⟩ := hdj
    have hE : 0 < p ^ e := pow_pos (by omega) e
    obtain ⟨E, hEdef⟩ : ∃ E, E = p ^ e := ⟨_, rfl⟩
    rw [pow_succ, ← hEdef] at ht
    rw [← hEdef] at hE
    have ht0 : t ≠ 0 := by
      rintro rfl
      simp at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have h1 : p * (t' + 1) = (p * t' + (p - 1)) + 1 := by rw [mul_add, mul_one]; omega
    have h2 : n + 1 = E * (p * t' + (p - 1)) + E := by rw [ht, mul_assoc, h1]; ring
    have hnE : n = E * (p * t' + (p - 1)) + (E - 1) := by omega
    have hdiv : n / E = p * t' + (p - 1) := by
      rw [hnE, Nat.mul_add_div hE, Nat.div_eq_of_lt (by omega), add_zero]
    have hmodp : (p * t' + (p - 1)) % p = p - 1 := by
      rw [Nat.mul_comm]
      exact Nat.mul_add_mod_of_lt (by omega)
    have hM : 1 ≤ p * t' + (p - 1) := by omega
    have hEM := Nat.mul_le_mul_left E hM
    have hEn : E ≤ n := by omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hj1, ?_⟩, ?_⟩
    · have hle : e ≤ Nat.log p n := le_log_aux hp2 (by rw [← hEdef]; exact hEn)
      omega
    · show p ≤ 2 * ((n / p ^ (e + 1 - 1)) % p)
      rw [Nat.add_sub_cancel, ← hEdef, hdiv, hmodp]
      omega
  calc a = (Finset.Icc 1 a).card := by simp
    _ ≤ _ := Finset.card_le_card hsub
