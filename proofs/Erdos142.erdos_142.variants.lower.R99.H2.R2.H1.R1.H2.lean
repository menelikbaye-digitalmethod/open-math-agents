import OMAReductions.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1
import Mathlib

-- Step Erdos142.erdos_142.variants.lower.R99.H2.R2.H1.R1.H2: hypothesis H2 of reduction Erdos142.erdos_142.variants.lower.R99.H2.R2.H1.R1
-- Credit: @lnv-louis

/-! A dyadic shell estimate for logarithmic increments. -/

open Real Finset

private noncomputable def increment (δ : ℝ) (n : ℕ) : ℝ :=
  log ((n : ℝ) + 2) ^ (1 + δ) - log ((n : ℝ) + 1) ^ (1 + δ)

private theorem increment_le {δ : ℝ} (hδ : 0 < δ) {n j : ℕ}
    (hlo : 2 ^ j ≤ n) (hhi : n < 2 ^ (j + 1)) :
    increment δ n ≤ ((1 + δ) * (2 : ℝ) ^ δ) * ((j : ℝ) + 1) ^ δ / (2 : ℝ) ^ j := by
  let F : ℝ → ℝ := fun x => log x ^ (1 + δ)
  have hd {x : ℝ} (hx : 0 < x) :
      HasDerivAt F ((1 + δ) * log x ^ δ * x⁻¹) x := by
    have he : 1 + δ - 1 = δ := by ring
    simpa only [F, he, Function.comp_def] using
      (hasDerivAt_rpow_const (x := log x) (p := 1 + δ) (Or.inr (by linarith))).comp x
        (hasDerivAt_log hx.ne')
  obtain ⟨x, hx, he⟩ := exists_hasDerivAt_eq_slope F
    (fun x => (1 + δ) * log x ^ δ * x⁻¹)
    (a := (n : ℝ) + 1) (b := (n : ℝ) + 2) (by linarith)
    (fun x hx => (hd (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])).continuousAt.continuousWithinAt)
    (fun x hx => hd (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]))
  have he' : (1 + δ) * log x ^ δ * x⁻¹ = increment δ n := by
    simpa only [F, increment, show (n : ℝ) + 2 - ((n : ℝ) + 1) = 1 by ring, div_one] using he
  have hxlo : (2 : ℝ) ^ j ≤ x := by
    have hn : (2 : ℝ) ^ j ≤ (n : ℝ) := by exact_mod_cast hlo
    linarith [hx.1]
  have hx1 : 1 ≤ x := by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n]
  have hupper : n + 2 ≤ 2 ^ (j + 2) := by
    have hp : 0 < 2 ^ (j + 1) := by positivity
    rw [show j + 2 = (j + 1) + 1 by omega, pow_succ]
    omega
  have hxhi : x ≤ (2 : ℝ) ^ (j + 2) := by
    have hn : (n : ℝ) + 2 ≤ (2 : ℝ) ^ (j + 2) := by exact_mod_cast hupper
    exact hx.2.le.trans hn
  have hlog : log x ≤ 2 * ((j : ℝ) + 1) := by
    calc
      log x ≤ log ((2 : ℝ) ^ (j + 2)) := log_le_log (by linarith) hxhi
      _ = ((j : ℝ) + 2) * log 2 := by rw [log_pow]; push_cast; ring
      _ ≤ 2 * ((j : ℝ) + 1) := by
        have h₂ : log (2 : ℝ) ≤ 1 := by
          have h := log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
          norm_num at h
          exact h
        calc
          _ ≤ ((j : ℝ) + 2) * 1 := mul_le_mul_of_nonneg_left h₂ (by positivity)
          _ ≤ _ := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp : log x ^ δ ≤ (2 : ℝ) ^ δ * ((j : ℝ) + 1) ^ δ := by
    rw [← mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    exact rpow_le_rpow (log_nonneg hx1) hlog hδ.le
  have hi : x⁻¹ ≤ ((2 : ℝ) ^ j)⁻¹ := inv_anti₀ (by positivity) hxlo
  rw [← he', div_eq_mul_inv, mul_assoc (1 + δ) ((2 : ℝ) ^ δ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hi (by positivity) (by positivity)

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R99_H2_R2_H1_R1.H2 := by
  classical
  intro δ hδ D
  let B := max D 0
  let K := (1 + δ) * (2 : ℝ) ^ δ
  let b : ℕ → ℝ := fun j => (K * B) * ((j : ℝ) + 1) ^ (-(1 + δ))
  have hB : 0 ≤ B := le_max_right _ _
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hb : ∀ j, 0 ≤ b j := fun j => mul_nonneg (mul_nonneg hK hB) (by positivity)
  have hs : Summable b := by
    have hs₀ : Summable (fun j : ℕ => (j : ℝ) ^ (-(1 + δ))) :=
      Real.summable_nat_rpow.mpr (by linarith)
    have hs₁ := (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ (-(1 + δ))) 1).2 hs₀
    simpa [b, Nat.cast_add] using hs₁.mul_left (K * B)
  refine ⟨max (increment δ 0) 0 + ∑' j, b j, fun A hA => ?_⟩
  let S := A.erase 0
  let J := S.image (Nat.log 2)
  have hmem {n j : ℕ} (hn : n ∈ S) (hj : Nat.log 2 n = j) :
      n ∈ A ∩ Ico (2 ^ j) (2 ^ (j + 1)) := by
    obtain ⟨hn0, hnA⟩ := mem_erase.mp hn
    refine mem_inter.mpr ⟨hnA, mem_Ico.mpr ⟨?_, ?_⟩⟩
    · simpa only [hj] using Nat.pow_log_le_self 2 hn0
    · simpa only [hj] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hblock (j : ℕ) : ∑ n ∈ S.filter (fun n => Nat.log 2 n = j), increment δ n ≤ b j := by
    let T := S.filter (fun n => Nat.log 2 n = j)
    let W := K * ((j : ℝ) + 1) ^ δ / (2 : ℝ) ^ j
    have hW : 0 ≤ W := div_nonneg (mul_nonneg hK (by positivity)) (by positivity)
    have hc : (T.card : ℝ) ≤ B * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + 2 * δ) := by
      calc
        _ ≤ ((A ∩ Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) := by
          exact_mod_cast card_le_card (fun n hn => hmem (mem_filter.mp hn).1 (mem_filter.mp hn).2)
        _ ≤ D * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + 2 * δ) := hA j
        _ ≤ _ := div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
    calc
      ∑ n ∈ T, increment δ n ≤ ∑ _n ∈ T, W := by
        apply sum_le_sum
        intro n hn
        obtain ⟨ha, he⟩ := mem_filter.mp hn
        obtain ⟨hl, hu⟩ := mem_Ico.mp (mem_inter.mp (hmem ha he)).2
        exact increment_le hδ hl hu
      _ = (T.card : ℝ) * W := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (B * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ (1 + 2 * δ)) * W :=
        mul_le_mul_of_nonneg_right hc hW
      _ = b j := by
        have hx : 0 < (j : ℝ) + 1 := by positivity
        have hy : (2 : ℝ) ^ j ≠ 0 := by positivity
        have he : -(1 + δ) = δ + (-(1 + 2 * δ)) := by ring
        change _ = (K * B) * ((j : ℝ) + 1) ^ (-(1 + δ))
        rw [he, rpow_add hx δ (-(1 + 2 * δ)), rpow_neg hx.le]
        dsimp only [W]
        field_simp [hy, (rpow_pos_of_pos hx (1 + 2 * δ)).ne']
  have hS : ∑ n ∈ S, increment δ n ≤ ∑' j, b j := by
    rw [← sum_fiberwise_of_maps_to (t := J) (fun n hn => mem_image_of_mem (Nat.log 2) hn)]
    exact (sum_le_sum fun j _ => hblock j).trans (hs.sum_le_tsum J (fun j _ => hb j))
  change ∑ n ∈ A, increment δ n ≤ _
  by_cases h0 : 0 ∈ A
  · have he := sum_erase_add A (increment δ) h0
    rw [← he]
    linarith [le_max_left (increment δ 0) 0]
  · have he : S = A := erase_eq_of_notMem h0
    rw [he] at hS
    linarith [le_max_right (increment δ 0) 0]
