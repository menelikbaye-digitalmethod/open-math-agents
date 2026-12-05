import OMAReductions.R_Erdos312_erdos_312_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos312_erdos_312_R2.H1 := by
  intro h2
  obtain ⟨c, hc, h⟩ := h2
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 / (2 * c), by positivity, fun K hK => ?_⟩
  have hK'1 : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hK'le : (⌊K⌋₊ : ℝ) ≤ K := Nat.floor_le (by linarith)
  have hK'gt : K < ⌊K⌋₊ + 1 := Nat.lt_floor_add_one K
  have hK'R1 : (1 : ℝ) ≤ ⌊K⌋₊ := by exact_mod_cast hK'1
  obtain ⟨N₀, hN⟩ := h ⌊K⌋₊ hK'1
  refine ⟨N₀, fun n a ⟨hn, hsum⟩ => ?_⟩
  have hq : ((⌊K⌋₊ : ℕ) : ℚ) < ∑ i : Fin n, (a i : ℚ)⁻¹ := by
    have : (((⌊K⌋₊ : ℕ) : ℚ) : ℝ) < ((∑ i : Fin n, (a i : ℚ)⁻¹ : ℚ) : ℝ) := by
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨S, hS1, hS2⟩ := hN n a hn hq
  have hs1 : ∑ i ∈ S, (a i : ℝ)⁻¹ ≤ 1 := by
    have := (Rat.cast_le (K := ℝ)).mpr hS2
    push_cast at this
    exact this
  have h1 : (2 : ℝ) ^ ⌊K⌋₊ * (1 - ∑ i ∈ S, (a i : ℝ)⁻¹) ^ c < 1 := by
    have := (Rat.cast_lt (K := ℝ)).mpr hS1
    push_cast at this
    exact this
  refine ⟨S, ?_, hs1⟩
  rcases eq_or_lt_of_le (sub_nonneg.mpr hs1) with ht | ht
  · have := Real.exp_pos (-(Real.log 2 / (2 * c) * K))
    linarith
  · have hpos : (0 : ℝ) < (2 : ℝ) ^ ⌊K⌋₊ * (1 - ∑ i ∈ S, (a i : ℝ)⁻¹) ^ c :=
      mul_pos (pow_pos two_pos _) (pow_pos ht _)
    have hlog := Real.log_lt_log hpos h1
    rw [Real.log_one, Real.log_mul (pow_pos two_pos _).ne' (pow_pos ht _).ne', Real.log_pow,
      Real.log_pow] at hlog
    have hKK : K * Real.log 2 < 2 * (⌊K⌋₊ : ℝ) * Real.log 2 := by nlinarith
    have key : Real.log (1 - ∑ i ∈ S, (a i : ℝ)⁻¹) < -(Real.log 2 / (2 * c) * K) := by
      rw [show -(Real.log 2 / (2 * (c : ℝ)) * K) = (-(Real.log 2 * K)) / (2 * c) by ring,
        lt_div_iff₀ (by positivity)]
      nlinarith
    have := (Real.log_lt_iff_lt_exp ht).mp key
    linarith
