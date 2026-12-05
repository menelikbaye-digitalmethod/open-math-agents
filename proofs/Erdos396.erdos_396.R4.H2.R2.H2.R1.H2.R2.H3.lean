import OMAReductions.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2

open Finset
open scoped BigOperators

private noncomputable def reciprocalDrop (p : ℕ) : ℝ := ((p - 1 : ℕ) : ℝ)⁻¹ - (p : ℝ)⁻¹

private theorem telescope (B Y : ℕ) (h : B ≤ Y) :
    ∑ p ∈ Ioc B Y, reciprocalDrop p = (B : ℝ)⁻¹ - (Y : ℝ)⁻¹ := by
  induction Y, h using Nat.le_induction with
  | base => simp
  | succ Y hY ih =>
    rw [sum_Ioc_succ_top hY, ih]
    simp only [reciprocalDrop, Nat.succ_sub_one]
    ring

private theorem term_bound (T p : ℕ) (hp : 1 < p) :
    ((T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) * reciprocalDrop p := by
  have hp0 : (0 : ℝ) < (p : ℝ) := by positivity
  have hp1 : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
  have heq : reciprocalDrop p = ((p : ℝ) * ((p - 1 : ℕ) : ℝ))⁻¹ := by
    unfold reciprocalDrop
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    have h : (p : ℝ) - 1 ≠ 0 := (sub_pos.mpr (by exact_mod_cast hp)).ne'
    field_simp [hp0.ne', h] <;> ring
  have hh : (((p : ℝ) ^ 2)⁻¹) ≤ reciprocalDrop p := by
    rw [heq]
    apply inv_anti₀ (by positivity)
    rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
    nlinarith
  calc ((T / p ^ 2 : ℕ) : ℝ) ≤ (T : ℝ) / (p : ℝ) ^ 2 := by
        apply (le_div_iff₀ (by positivity)).2
        exact_mod_cast Nat.div_mul_le_self T (p ^ 2)
    _ ≤ (T : ℝ) * reciprocalDrop p := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R4_H2_R2_H2_R1_H2_R2.H3 := by
  intro k C
  let K := C * (k + 1)
  let B := max (k + 2) (4 * K + 1)
  refine ⟨B, le_max_left _ _, B, le_rfl, fun Y hY => ?_⟩
  let P := (Ioc B Y).filter Nat.Prime
  have hB : 4 * K + 1 ≤ B := le_max_right _ _
  have hB2 : 2 ≤ B := (by omega : 2 ≤ k + 2).trans (le_max_left _ _)
  have hBR : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hYR : (0 : ℝ) < Y := by exact_mod_cast (by omega : 0 < Y)
  have hcard : P.card ≤ Y := (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  have htail : ∑ p ∈ P, reciprocalDrop p ≤ (B : ℝ)⁻¹ := by
    calc ∑ p ∈ P, reciprocalDrop p ≤ ∑ p ∈ Ioc B Y, reciprocalDrop p := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro p hp _
          have hp' : 1 < p := by have := (mem_Ioc.mp hp).1; omega
          have h : 0 ≤ ((1 / p ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
          simpa only [Nat.cast_one, one_mul] using h.trans (term_bound 1 p hp')
      _ ≤ (B : ℝ)⁻¹ := by rw [telescope B Y hY]; exact sub_le_self _ (by positivity)
  have hsum : ((∑ p ∈ P, (Y ^ 2 / p ^ 2 + 1 : ℕ) : ℕ) : ℝ) ≤
      (Y : ℝ) ^ 2 * (B : ℝ)⁻¹ + Y := by
    simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_one]
    calc ∑ p ∈ P, (((Y ^ 2 / p ^ 2 : ℕ) : ℝ) + 1) ≤
        ∑ p ∈ P, ((Y : ℝ) ^ 2 * reciprocalDrop p + 1) := by
          apply sum_le_sum
          intro p hp
          have hp' := (mem_filter.mp hp).2.one_lt
          have hterm := term_bound (Y ^ 2) p hp'
          have he : ((Y ^ 2 : ℕ) : ℝ) = (Y : ℝ) ^ 2 := by norm_cast
          rw [he] at hterm
          exact add_le_add hterm le_rfl
      _ = (Y : ℝ) ^ 2 * (∑ p ∈ P, reciprocalDrop p) + P.card := by rw [sum_add_distrib, ← mul_sum]; simp
      _ ≤ (Y : ℝ) ^ 2 * (B : ℝ)⁻¹ + Y :=
        add_le_add (mul_le_mul_of_nonneg_left htail (by positivity)) (by exact_mod_cast hcard)
  have hKBR : (4 : ℝ) * K ≤ B := by exact_mod_cast (by omega : 4 * K ≤ B)
  have hKYR : (4 : ℝ) * K ≤ Y := by exact_mod_cast (by omega : 4 * K ≤ Y)
  have hKB : (K : ℝ) * (B : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hBR]
    linarith
  have hKY : (K : ℝ) * (Y : ℝ) ≤ (Y : ℝ)^2 / 4 := by
    nlinarith [mul_le_mul_of_nonneg_right hKYR hYR.le]
  have hlt : (K : ℝ) * ((∑ p ∈ P, (Y ^ 2 / p ^ 2 + 1 : ℕ) : ℕ) : ℝ) <
      (Y : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_lt (by
      nlinarith [mul_le_mul_of_nonneg_left hKB (sq_nonneg (Y : ℝ)), sq_pos_of_pos hYR])
  change C * ((k + 1) * ∑ p ∈ P, (Y ^ 2 / p ^ 2 + 1)) < Y ^ 2
  rw [← Nat.mul_assoc, ← show K = C * (k + 1) by rfl]
  exact_mod_cast hlt
