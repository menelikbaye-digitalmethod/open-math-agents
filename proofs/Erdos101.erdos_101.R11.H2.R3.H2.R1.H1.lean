import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3_H2_R1
import Mathlib
namespace OMAProof84579H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R1.H1 := by
  intro ρ hρ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈1 / ρ⌉₊ + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < M := by linarith
  refine ⟨1 / M, by positivity, 1, ?_⟩
  intro W Q hN deg hdeg_le hdeg_ge
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = W.card := ⟨_, rfl⟩
  rw [← hn] at hN hdeg_le hdeg_ge ⊢
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hτn : 0 < ρ * n := by positivity
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, d0 = ⌈ρ * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have hd0R : ρ * (n : ℝ) ≤ d0 := by rw [hd0]; exact Nat.le_ceil _
  have hd0pos : 0 < d0 := by rw [hd0]; exact Nat.ceil_pos.mpr hτn
  have hd0posR : (0 : ℝ) < d0 := by exact_mod_cast hd0pos
  have hdge : ∀ p ∈ W, d0 ≤ deg p := by
    intro p hp
    rw [hd0]; exact Nat.ceil_le.mpr (hdeg_ge p hp)
  let f : ℂ → ℕ := fun p => Nat.log 2 (deg p / d0)
  have hkne : ∀ p ∈ W, deg p / d0 ≠ 0 := by
    intro p hp
    exact (Nat.div_pos (hdge p hp) hd0pos).ne'
  have hmaps : ∀ p ∈ W, f p ∈ Finset.range M := by
    intro p hp
    rw [Finset.mem_range]
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hp)
    have h2 : f p < 2 ^ f p := Nat.lt_two_pow_self
    have h3 : deg p / d0 ≤ ⌈1 / ρ⌉₊ := by
      have hdn : deg p ≤ n := by have := hdeg_le p hp; omega
      have hdnR : (deg p : ℝ) ≤ n := by exact_mod_cast hdn
      have hc : ((deg p / d0 : ℕ) : ℝ) ≤ (deg p : ℝ) / d0 := Nat.cast_div_le
      have hc2 : (deg p : ℝ) / d0 ≤ 1 / ρ := by
        rw [div_le_div_iff₀ hd0posR hρ]
        nlinarith
      have hc3 : 1 / ρ ≤ (⌈1 / ρ⌉₊ : ℝ) := Nat.le_ceil _
      exact_mod_cast hc.trans (hc2.trans hc3)
    omega
  have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hb : (Finset.range M).card • ((W.card : ℝ) / M) ≤ (W.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hMpos.ne']
  obtain ⟨j, -, hj⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  rw [← hn] at hj
  have hcW : 1 / M * (n : ℝ) = (n : ℝ) / M := by ring
  have hWbig : 1 / M * (n : ℝ) ≤ ((W.filter (fun p => f p = j)).card : ℝ) := by rw [hcW]; exact hj
  have hWpos : (0 : ℝ) < 1 / M * n := by positivity
  have hD : ρ * (n : ℝ) ≤ ((d0 * 2 ^ j : ℕ) : ℝ) := by
    have h2 : (d0 : ℝ) ≤ ((d0 * 2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right d0 (by positivity)
    linarith
  refine ⟨W.filter (fun p => f p = j), d0 * 2 ^ j, Finset.filter_subset _ _, hWbig, hD, ?_, ?_, ?_⟩
  · have hpos : 0 < (W.filter (fun p => f p = j)).card := by
      have : (0 : ℝ) < (W.filter (fun p => f p = j)).card := by linarith
      exact_mod_cast this
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨hpW, hpj⟩ := Finset.mem_filter.mp hp
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hpW)
    have h2 : d0 * (deg p / d0) ≤ deg p := Nat.mul_div_le _ _
    have h3 : d0 * 2 ^ j ≤ d0 * (deg p / d0) := by rw [← hpj]; exact Nat.mul_le_mul_left _ h1
    have h4 := hdeg_le p hpW
    omega
  · have h0 : (0 : ℝ) ≤ 1 / M := by positivity
    calc 1 / M * ρ * (n : ℝ) ^ 2 = (1 / M * n) * (ρ * n) := by ring
      _ ≤ ((W.filter (fun p => f p = j)).card : ℝ) * ((d0 * 2 ^ j : ℕ) : ℝ) :=
          mul_le_mul hWbig hD hτn.le (Nat.cast_nonneg _)
  · intro p hp
    obtain ⟨hpW, hpj⟩ := Finset.mem_filter.mp hp
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hpW)
    have h1' : deg p / d0 < 2 ^ (f p).succ := Nat.lt_pow_succ_log_self (by norm_num) _
    have h2 : d0 * (deg p / d0) ≤ deg p := Nat.mul_div_le _ _
    have h2' : deg p < d0 * (deg p / d0 + 1) := Nat.lt_mul_div_succ _ hd0pos
    rw [hpj] at h1 h1'
    have h3 : d0 * 2 ^ j ≤ d0 * (deg p / d0) := Nat.mul_le_mul_left _ h1
    have h3' : d0 * (deg p / d0 + 1) ≤ d0 * 2 ^ j.succ := Nat.mul_le_mul_left _ h1'
    rw [pow_succ] at h3'
    refine ⟨h3.trans h2, ?_⟩
    calc deg p < d0 * (deg p / d0 + 1) := h2'
      _ ≤ d0 * (2 ^ j * 2) := h3'
      _ = 2 * (d0 * 2 ^ j) := by ring

end OMAProof84579H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R1.H1 := OMAProof84579H1.main
