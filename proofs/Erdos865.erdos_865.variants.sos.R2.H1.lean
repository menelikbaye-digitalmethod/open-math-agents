import OMAReductions.R_Erdos865_erdos_865_variants_sos_R2
import Mathlib

open Finset Filter Asymptotics

theorem OMA.solution : OMA.R_Erdos865_erdos_865_variants_sos_R2.H1 := by
  intro hcore k hk
  set c : ℝ := (1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) with hcdef
  set D : ℝ := 2 * 4 ^ (k - 2) with hD
  have hDpos : 0 < D := by positivity
  have hc0 : 0 ≤ c := by positivity
  have hcD : c * D = ((4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), 4 ^ (k - 2 - r) : ℕ) : ℝ) := by
    push_cast
    rw [hcdef, hD]
    have hterm : ∀ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r * 4 ^ (k - 2) = (4 : ℝ) ^ (k - 2 - r) := by
      intro r hr
      have hrk : r ≤ k - 2 := (Finset.mem_Icc.1 hr).2
      have h1 : ((1:ℝ) / 4) ^ r * 4 ^ r = 1 := by rw [← mul_pow]; norm_num
      calc (1 / 4 : ℝ) ^ r * 4 ^ (k - 2) = (1 / 4 : ℝ) ^ r * (4 ^ (k - 2 - r) * 4 ^ r) := by
            rw [← pow_add, Nat.sub_add_cancel hrk]
        _ = 4 ^ (k - 2 - r) * ((1 / 4 : ℝ) ^ r * 4 ^ r) := by ring
        _ = 4 ^ (k - 2 - r) := by rw [h1, mul_one]
    calc (1 / 2 : ℝ) * (1 + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r) * (2 * 4 ^ (k - 2))
        = 4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), (1 / 4 : ℝ) ^ r * 4 ^ (k - 2) := by
          rw [← Finset.sum_mul]; ring
      _ = 4 ^ (k - 2) + ∑ r ∈ Icc 1 (k - 2), (4 : ℝ) ^ (k - 2 - r) := by
          rw [Finset.sum_congr rfl hterm]
  unfold Asymptotics.IsEquivalent
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  have hj0 : (0:ℝ) < j := lt_trans (by positivity) hj
  have hj1 : 1 ≤ j := by
    have : 0 < j := by exact_mod_cast hj0
    omega
  have hjε : 1 / (j:ℝ) < ε := by
    rw [div_lt_iff₀ hj0]
    rw [div_lt_iff₀ hε] at hj
    linarith
  obtain ⟨N₀, hN₀⟩ := hcore k hk j hj1
  rw [eventually_atTop]
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN₀ N hN
  have h1R : (j:ℝ) * (D * (Erdos865.f N k : ℝ)) ≤ ((j:ℝ) + 1) * (c * D * N) := by
    rw [hcD, hD]; exact_mod_cast h1
  have h2R : ((j:ℝ) - 1) * (c * D * N) ≤ (j:ℝ) * (D * (Erdos865.f N k : ℝ)) := by
    rw [hcD, hD]
    have := h2
    have hcast : (((j - 1 : ℕ)) : ℝ) = (j:ℝ) - 1 := by rw [Nat.cast_sub hj1]; simp
    rw [← hcast]
    exact_mod_cast this
  have hNn : (0:ℝ) ≤ N := Nat.cast_nonneg _
  have hcN : 0 ≤ c * N := mul_nonneg hc0 hNn
  set F : ℝ := (Erdos865.f N k : ℝ)
  have a1 : (j:ℝ) * F ≤ ((j:ℝ) + 1) * (c * N) := by
    have : D * ((j:ℝ) * F) ≤ D * (((j:ℝ) + 1) * (c * N)) := by nlinarith
    exact le_of_mul_le_mul_left this hDpos
  have a2 : ((j:ℝ) - 1) * (c * N) ≤ (j:ℝ) * F := by
    have : D * (((j:ℝ) - 1) * (c * N)) ≤ D * ((j:ℝ) * F) := by nlinarith
    exact le_of_mul_le_mul_left this hDpos
  simp only [Pi.sub_apply, Real.norm_eq_abs]
  rw [abs_of_nonneg hcN, abs_le]
  have hεc := mul_le_mul_of_nonneg_right hjε.le hcN
  constructor
  · have : (j:ℝ) * (-(c * N) / j) ≤ (j:ℝ) * (F - c * N) := by
      field_simp
      linarith
    have := le_of_mul_le_mul_left this hj0
    have e : -(c * N) / j = -(1 / (j:ℝ) * (c * N)) := by ring
    linarith
  · have : (j:ℝ) * (F - c * N) ≤ (j:ℝ) * ((c * N) / j) := by
      field_simp
      linarith
    have := le_of_mul_le_mul_left this hj0
    have e : (c * N) / j = 1 / (j:ℝ) * (c * N) := by ring
    linarith
