import OMAReductions.R_Erdos887_erdos_887_parts_ii_R1
import Mathlib

open Filter Finset Real in
theorem OMA.solution : OMA.R_Erdos887_erdos_887_parts_ii_R1.H1 := by
  rintro ⟨K, hK⟩
  refine ⟨K, fun C hC => ?_⟩
  obtain ⟨N, hN⟩ := hK (⌈(2 * C + C ^ 2) ^ 4⌉₊ + 1) (by omega)
  filter_upwards [eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  refine le_trans (Finset.card_le_card ?_) (hN n hnN)
  intro d hd
  rw [Finset.mem_filter, Finset.mem_Ioo] at hd
  obtain ⟨⟨hd1, hd2⟩, hdn⟩ := hd
  rw [Finset.mem_filter, Nat.mem_divisors]
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = (n : ℝ) ^ ((1 : ℝ) / 4) := ⟨_, rfl⟩
  rw [← ht] at hd2
  have ht1 : 1 ≤ t := by rw [ht]; exact Real.one_le_rpow hnR (by norm_num)
  have ht4 : t ^ 4 = (n : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hsq : √(n : ℝ) = t ^ 2 := by
    rw [← ht4, show t ^ 4 = (t ^ 2) ^ 2 by ring]; exact Real.sqrt_sq (by positivity)
  have hdlo : √(n : ℝ) < (d : ℝ) := (Nat.floor_lt (Real.sqrt_nonneg _)).mp hd1
  have hdhi : (d : ℝ) < √(n : ℝ) + C * t := Nat.lt_ceil.mp hd2
  rw [hsq] at hdlo hdhi
  have hd0 : (0 : ℝ) < (d : ℝ) := by nlinarith
  have h1 : (n : ℝ) < (d : ℝ) ^ 2 := by rw [← ht4]; nlinarith
  have hlt : n < d ^ 2 := by exact_mod_cast h1
  refine ⟨⟨hdn, by omega⟩, hlt, ?_⟩
  have h2 : ((d ^ 2 - n : ℕ) : ℝ) = (d : ℝ) ^ 2 - (n : ℝ) := by
    rw [Nat.cast_sub hlt.le]; push_cast; ring
  have h3 : (d : ℝ) ^ 2 - (n : ℝ) < (2 * C + C ^ 2) * t ^ 3 := by
    have ha : (d : ℝ) ^ 2 < (t ^ 2 + C * t) ^ 2 := pow_lt_pow_left₀ hdhi hd0.le (by norm_num)
    have hb : C ^ 2 * t ^ 2 ≤ C ^ 2 * t ^ 3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith [pow_pos (lt_of_lt_of_le one_pos ht1) 2]
    rw [← ht4]; nlinarith
  have h4 : ((d : ℝ) ^ 2 - (n : ℝ)) ^ 4 < ((2 * C + C ^ 2) * t ^ 3) ^ 4 :=
    pow_lt_pow_left₀ h3 (by linarith) (by norm_num)
  have h5 : ((2 * C + C ^ 2) * t ^ 3) ^ 4 = (2 * C + C ^ 2) ^ 4 * (n : ℝ) ^ 3 := by
    rw [← ht4]; ring
  have h6 : (2 * C + C ^ 2) ^ 4 ≤ ((⌈(2 * C + C ^ 2) ^ 4⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil ((2 * C + C ^ 2) ^ 4)]
  have h7 : (((d ^ 2 - n) ^ 4 : ℕ) : ℝ)
      < (((⌈(2 * C + C ^ 2) ^ 4⌉₊ + 1) * n ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_pow, h2, Nat.cast_mul, Nat.cast_pow]
    calc ((d : ℝ) ^ 2 - (n : ℝ)) ^ 4 < (2 * C + C ^ 2) ^ 4 * (n : ℝ) ^ 3 := by rw [← h5]; exact h4
      _ ≤ _ := mul_le_mul_of_nonneg_right h6 (by positivity)
  exact_mod_cast h7
