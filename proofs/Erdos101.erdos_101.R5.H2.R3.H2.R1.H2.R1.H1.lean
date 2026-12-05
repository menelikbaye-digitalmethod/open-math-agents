import OMAReductions.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R1
import Mathlib
namespace OMAProof85053H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R1.H1 := by
  intro τ hτ
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = ⌈1 / τ⌉₊ + 1 := ⟨_, rfl⟩
  have hM1 : 1 ≤ M := by omega
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  have hMpos : (0 : ℝ) < M := by linarith
  refine ⟨τ / M, div_pos hτ hMpos, 1, ?_⟩
  intro V W B hN hWV hW hdeg
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = V.card := ⟨_, rfl⟩
  rw [← hn] at hN hW hdeg ⊢
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hN
  have hτn : 0 < τ * n := by positivity
  obtain ⟨d0, hd0⟩ : ∃ d0 : ℕ, d0 = ⌈τ * (n : ℝ)⌉₊ := ⟨_, rfl⟩
  have hd0R : τ * (n : ℝ) ≤ d0 := by rw [hd0]; exact Nat.le_ceil _
  have hd0pos : 0 < d0 := by rw [hd0]; exact Nat.ceil_pos.mpr hτn
  have hd0posR : (0 : ℝ) < d0 := by exact_mod_cast hd0pos
  let deg : ℝ² → ℕ := fun p => (B.filter (fun L => p ∈ L)).card
  have hdeg_ge : ∀ p ∈ W, d0 ≤ deg p := by
    intro p hp
    rw [hd0]; exact Nat.ceil_le.mpr (hdeg p hp).1
  have hdeg_le : ∀ p ∈ W, 3 * deg p ≤ n - 1 := fun p hp => (hdeg p hp).2
  let f : ℝ² → ℕ := fun p => Nat.log 2 (deg p / d0)
  have hkne : ∀ p ∈ W, deg p / d0 ≠ 0 := by
    intro p hp
    have := hdeg_ge p hp
    exact (Nat.div_pos this hd0pos).ne'
  have hmaps : ∀ p ∈ W, f p ∈ Finset.range M := by
    intro p hp
    rw [Finset.mem_range]
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hp)
    have h2 : f p < 2 ^ f p := Nat.lt_two_pow_self
    have h3 : deg p / d0 ≤ ⌈1 / τ⌉₊ := by
      have hdn : deg p ≤ n := by have := hdeg_le p hp; omega
      have hdnR : (deg p : ℝ) ≤ n := by exact_mod_cast hdn
      have hc : ((deg p / d0 : ℕ) : ℝ) ≤ (deg p : ℝ) / d0 := Nat.cast_div_le
      have hc2 : (deg p : ℝ) / d0 ≤ 1 / τ := by
        rw [div_le_div_iff₀ hd0posR hτ]
        nlinarith
      have hc3 : 1 / τ ≤ (⌈1 / τ⌉₊ : ℝ) := Nat.le_ceil _
      exact_mod_cast hc.trans (hc2.trans hc3)
    omega
  have hne : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
  have hb : (Finset.range M).card • ((W.card : ℝ) / M) ≤ (W.card : ℝ) := by
    rw [Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hMpos.ne']
  obtain ⟨j, -, hj⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hmaps hne hb
  have hcW : τ / M * (n : ℝ) ≤ (W.card : ℝ) / M := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hW hMpos.le
  have hWpos : (0 : ℝ) < τ / M * n := by positivity
  refine ⟨W.filter (fun p => f p = j), Finset.filter_subset _ _, d0 * 2 ^ j, hcW.trans hj, ?_, ?_, ?_⟩
  · have h1 : τ / M * (n : ℝ) ≤ τ * n := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_self hτ.le hMR
    have h2 : (d0 : ℝ) ≤ ((d0 * 2 ^ j : ℕ) : ℝ) := by
      exact_mod_cast Nat.le_mul_of_pos_right d0 (by positivity)
    linarith
  · have hpos : 0 < (W.filter (fun p => f p = j)).card := by
      have : (0 : ℝ) < (W.filter (fun p => f p = j)).card := by linarith [hcW.trans hj]
      exact_mod_cast this
    obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
    obtain ⟨hpW, hpj⟩ := Finset.mem_filter.mp hp
    have h1 : 2 ^ f p ≤ deg p / d0 := Nat.pow_log_le_self 2 (hkne p hpW)
    have h2 : d0 * (deg p / d0) ≤ deg p := Nat.mul_div_le _ _
    have h3 : d0 * 2 ^ j ≤ d0 * (deg p / d0) := by rw [← hpj]; exact Nat.mul_le_mul_left _ h1
    have h4 := hdeg_le p hpW
    show 3 * (d0 * 2 ^ j) ≤ n
    omega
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
    show deg p < 2 * (d0 * 2 ^ j)
    calc deg p < d0 * (deg p / d0 + 1) := h2'
      _ ≤ d0 * (2 ^ j * 2) := h3'
      _ = 2 * (d0 * 2 ^ j) := by ring

end OMAProof85053H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R3_H2_R1_H2_R1.H1 := OMAProof85053H1.main
