import OMAReductions.R_Erdos101_erdos_101_R11_H2_R2_H2_R2
import Mathlib

/-! Dyadic degree-shell extraction for `Erdos101.erdos_101.R11.H2.R2.H2.R2.H1`. -/

open Finset
open scoped Classical

private lemma dyadic_bucket_exists {D₀ x : ℕ} :
    ∀ m : ℕ, D₀ ≤ x → x < 2 ^ m * D₀ → ∃ j < m, 2 ^ j * D₀ ≤ x ∧ x < 2 ^ (j + 1) * D₀ := by
  intro m
  induction m with
  | zero => intro h1 h2; simp at h2; omega
  | succ k ih =>
    intro h1 h2
    by_cases hlt : x < 2 ^ k * D₀
    · obtain ⟨j, hj, hlo, hhi⟩ := ih h1 hlt
      exact ⟨j, Nat.lt_succ_of_lt hj, hlo, hhi⟩
    · exact ⟨k, Nat.lt_succ_self k, by omega, h2⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R2_H2_R2.H1 := by
  intro τ hτ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / τ)
  have hKpos : 0 < K := by
    have : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK
    exact_mod_cast this
  refine ⟨min (τ / K) (τ / 2), lt_min (by positivity) (by positivity), K, ?_⟩
  intro Z Z_h Q hKZ _ hZh_card hdeg
  have hn_pos_nat : 0 < Z.card := lt_of_lt_of_le hKpos hKZ
  have hn_pos : (0 : ℝ) < (Z.card : ℝ) := by exact_mod_cast hn_pos_nat
  have h2lt : (2 : ℝ) < τ * (Z.card : ℝ) := by
    have h1 : (2 : ℝ) / τ < (Z.card : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hKZ)
    have h2 := (div_lt_iff₀ hτ).mp h1
    linarith
  set D₀ := ⌊τ * (Z.card : ℝ)⌋₊
  have hD₀_lb : (τ / 2) * (Z.card : ℝ) < (D₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (τ * (Z.card : ℝ))
    linarith
  have h2pow_gt : (Z.card : ℝ) < (2 ^ K : ℝ) * (D₀ : ℝ) := by
    have hK2 : (K : ℝ) < (2 ^ K : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := K)
    have h1 : (2 : ℝ) / τ < (2 ^ K : ℝ) := lt_trans hK hK2
    have hmul := mul_lt_mul h1 hD₀_lb.le (by positivity) (by positivity)
    have heq : (2 / τ) * ((τ / 2) * (Z.card : ℝ)) = (Z.card : ℝ) := by field_simp [hτ.ne']
    linarith
  have h2pow_nat : Z.card < 2 ^ K * D₀ := by exact_mod_cast h2pow_gt
  let B : ℕ → Finset ℂ := fun j =>
    Z_h.filter (fun z => 2 ^ j * D₀ ≤ (Q.filter (fun F => z ∈ F)).card ∧
      (Q.filter (fun F => z ∈ F)).card < 2 ^ (j + 1) * D₀)
  have hcov : Z_h ⊆ (Finset.range K).biUnion B := by
    intro z hz
    have hlo : D₀ ≤ (Q.filter (fun F => z ∈ F)).card := Nat.floor_le_of_le (hdeg z hz).1
    have hhi : (Q.filter (fun F => z ∈ F)).card < 2 ^ K * D₀ := by
      have h3 := (hdeg z hz).2
      omega
    obtain ⟨j, hj, hjlo, hjhi⟩ := dyadic_bucket_exists K hlo hhi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj,
      Finset.mem_filter.mpr ⟨hz, hjlo, hjhi⟩⟩
  have hsum : Z_h.card ≤ ∑ j ∈ Finset.range K, (B j).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hKne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr hKpos.ne'
  obtain ⟨j, _, hjmax⟩ := Finset.exists_max_image (Finset.range K) (fun i => (B i).card) hKne
  have hle_mul : Z_h.card ≤ K * (B j).card := by
    calc
      Z_h.card ≤ ∑ i ∈ Finset.range K, (B i).card := hsum
      _ ≤ ∑ _i ∈ Finset.range K, (B j).card := Finset.sum_le_sum fun i hi => hjmax i hi
      _ = K * (B j).card := by simp
  refine ⟨B j, Finset.filter_subset _ _, 2 ^ j * D₀, ?_, ?_, ?_, ?_⟩
  · have hKreal : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hKpos
    have hcast : (Z_h.card : ℝ) ≤ (K : ℝ) * ((B j).card : ℝ) := by exact_mod_cast hle_mul
    have hdiv : (τ / K) * (Z.card : ℝ) ≤ ((B j).card : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hKreal]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le) hdiv
  · have hpow1 : (D₀ : ℝ) ≤ ((2 ^ j * D₀ : ℕ) : ℝ) := by
      have : D₀ ≤ 2 ^ j * D₀ := Nat.le_mul_of_pos_left D₀ (by positivity)
      exact_mod_cast this
    have hmin : min (τ / K) (τ / 2) * (Z.card : ℝ) ≤ (τ / 2) * (Z.card : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hn_pos.le
    linarith
  · have hBpos : 0 < (B j).card := by
      have hpos : (0 : ℝ) < (Z_h.card : ℝ) := lt_of_lt_of_le (by positivity) hZh_card
      have hZpos : 0 < Z_h.card := by exact_mod_cast hpos
      by_contra h0
      have hEq0 : (B j).card = 0 := by omega
      rw [hEq0, mul_zero] at hle_mul
      omega
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hBpos
    have h1 := (Finset.mem_filter.mp hz₀).2.1
    have h3 := (hdeg z₀ (Finset.mem_filter.mp hz₀).1).2
    omega
  · intro z hz
    obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hz
    refine ⟨hlo, ?_⟩
    rw [pow_succ', mul_assoc] at hhi
    exact hhi
