import OMAStatements.S_oeis_a226264
import Mathlib

namespace OMA.A226264proof

open OMA.S_oeis_a226264 PowerSeries

def u (j : ℕ) : ℚ := 1 - (1 / 2 : ℚ) ^ j

lemma u_pos (j : ℕ) (hj : 1 ≤ j) : 0 < u j := by
  unfold u
  have : (1 / 2 : ℚ) ^ j ≤ 1 / 2 := by
    calc (1 / 2 : ℚ) ^ j ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ = 1 / 2 := by norm_num
  linarith

lemma term (m k : ℕ) (hk : k ≤ m) : 1 - (2 : ℚ) ^ (-(m : ℤ)) * 2 ^ k = u (m - k) := by
  unfold u
  rw [zpow_neg, zpow_natCast]
  congr 1
  obtain ⟨d, rfl⟩ : ∃ d, m = k + d := ⟨m - k, by omega⟩
  rw [show k + d - k = d by omega, pow_add]
  field_simp
  rw [← mul_pow]; norm_num

lemma QP1 (n : ℕ) : QP ((2 : ℚ) ^ (-((n : ℤ) + 1))) 2 n = ∏ k ∈ Finset.range n, u (k + 1 + 1) := by
  unfold QP
  rw [← Finset.prod_range_reflect (fun k => u (k + 1 + 1))]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [show -((n : ℤ) + 1) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, term _ _ (by omega)]
  congr 1; omega

lemma QP2 (n : ℕ) : QP ((2 : ℚ) ^ (-(n : ℤ))) 2 n = ∏ k ∈ Finset.range n, u (k + 1) := by
  unfold QP
  rw [← Finset.prod_range_reflect (fun k => u (k + 1))]
  refine Finset.prod_congr rfl fun k hk => ?_
  rw [Finset.mem_range] at hk
  rw [term _ _ (by omega)]
  congr 1; omega

lemma tele (n : ℕ) : (∏ k ∈ Finset.range n, u (k + 1 + 1)) * u (0 + 1) =
    (∏ k ∈ Finset.range n, u (k + 1)) * u (n + 1) := by
  rw [← Finset.prod_range_succ' (fun k => u (k + 1)) n, Finset.prod_range_succ]

lemma closed (n : ℕ) : a n = 12 * (2 ^ (1 + n) - 1) := by
  unfold a
  rw [QP1, QP2]
  have hR : (∏ k ∈ Finset.range n, u (k + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => (u_pos _ (by omega)).ne'
  have ht := tele n
  have hu1 : u (0 + 1) = 1 / 2 := by unfold u; norm_num
  rw [hu1] at ht
  have hR1 : (∏ k ∈ Finset.range n, u (k + 1 + 1)) = 2 * (∏ k ∈ Finset.range n, u (k + 1)) * u (n + 1) := by
    linear_combination 2 * ht
  rw [hR1, show ((2 : ℚ) ^ (n + 3)) ^ n = 2 ^ n * ((2 : ℚ) ^ (n + 2)) ^ n by
    rw [← mul_pow]; ring]
  have h2 : ((2 : ℚ) ^ (n + 2)) ^ n ≠ 0 := by positivity
  field_simp
  unfold u
  rw [show (1 / 2 : ℚ) ^ (n + 1) = 1 / 2 ^ (n + 1) by rw [div_pow, one_pow]]
  field_simp
  ring

lemma vals : a 0 = 12 ∧ a 1 = 36 ∧ a 2 = 84 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [closed] <;> norm_num

theorem a226264 : type_of% @OMA.S_oeis_a226264.main := by
  refine ⟨fun n _ => closed n, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    rw [closed, closed, closed, show m + 3 - 1 = m + 2 by omega, show m + 3 - 2 = m + 1 by omega]
    ring
  · rw [show PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n) * ((1 - X) * (1 - 2 * X)) =
        PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)
          - C 3 * (X ^ 1 * PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n))
          + C 2 * (X ^ 2 * PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) by
        simp only [map_ofNat]; ring,
      show (12 * X * (3 - 2 * X) : ℚ⟦X⟧) = C 36 * X ^ 1 - C 24 * X ^ 2 by simp only [map_ofNat]; ring]
    ext n
    simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow, coeff_X_pow_mul', coeff_mk]
    rcases Nat.lt_or_ge n 3 with h | h
    · obtain ⟨v0, v1, v2⟩ := vals
      interval_cases n <;> norm_num [v1, v2]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      have h1 : ∀ j, j ≤ 2 → (j ≤ m + 3 ↔ True) := fun j hj => by simp; omega
      have h2 : ∀ j, j ≤ 2 → (m + 3 = j ↔ False) := fun j hj => by simp; omega
      have h3 : ∀ j, j ≤ 2 → m + 3 - j = m + (3 - j) := fun j hj => by omega
      have h4 : ∀ j, (m + (j + 1) = 0 ↔ False) := fun j => by simp
      simp (disch := omega) only [h1, h2, h3, if_true, if_false, Nat.reduceSub, mul_zero,
        sub_zero, add_zero] 
      simp only [h4, show m + 3 = m + (2 + 1) by ring, show m + 2 = m + (1 + 1) by ring,
        show m + 1 = m + (0 + 1) by ring, if_false]
      rw [closed, closed, closed]
      ring

end OMA.A226264proof

theorem OMA.solution : type_of% @OMA.S_oeis_a226264.main := OMA.A226264proof.a226264
