import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2
import Mathlib

/-! Proof of `Erdos142.erdos_142.variants.lower.R41.H1.R1.H1.R2.H2`. -/

namespace OMA.P_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H2

open Real

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ j ∈ Finset.range M, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 := by
  have hstrong : ∀ m : ℕ, 1 ≤ m →
      ∑ j ∈ Finset.range m, (1 : ℝ) / ((j : ℝ) + 1) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm0
      · simp; norm_num
      · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
        have ih' := ih hm1
        rw [Finset.sum_range_succ]
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm1pos : (0 : ℝ) < (m : ℝ) + 1 := by linarith
        have hstep : (1 : ℝ) / ((m : ℝ) + 1) ^ 2 ≤ 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) := by
          rw [div_sub_div _ _ hmpos.ne' hm1pos.ne', one_mul, mul_one,
              show (m : ℝ) + 1 - (m : ℝ) = 1 by ring]
          refine one_div_le_one_div_of_le (mul_pos hmpos hm1pos) ?_
          nlinarith
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        linarith
  rcases eq_or_ne M 0 with rfl | hM0
  · simp
  · have hM1 : 1 ≤ M := Nat.pos_of_ne_zero hM0
    have h1 := hstrong M hM1
    have hpos : (0 : ℝ) < 1 / (M : ℝ) := by positivity
    linarith

private theorem main_proof :
    ∀ K : ℝ, 0 ≤ K → ∃ C : ℝ, ∀ T : Finset ℕ,
      (∀ j : ℕ, ((T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) *
        ((j : ℝ) + 1) ^ 4 ≤ K * (2 : ℝ) ^ j) →
      ∑ x ∈ T, (log (x : ℝ)) ^ 2 / x ≤ C := by
  intro K hK
  refine ⟨2 * K * (log 2) ^ 2, fun T hT => ?_⟩
  let M : ℕ := T.sup (fun x => Nat.log 2 x + 1)
  let Tpos : Finset ℕ := T.filter (fun x => 0 < x)
  have hsum_pos : ∑ x ∈ T, (log (x : ℝ)) ^ 2 / x = ∑ x ∈ Tpos, (log (x : ℝ)) ^ 2 / x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < x
    · simp [hx]
    · have hx0 : x = 0 := by omega
      subst hx0
      simp
  rw [hsum_pos]
  have hsub_biUnion : Tpos ⊆ (Finset.range M).biUnion (fun j => T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro x hx
    have ⟨hxT, hxpos⟩ := Finset.mem_filter.mp hx
    rw [Finset.mem_biUnion]
    refine ⟨Nat.log 2 x, ?_, ?_⟩
    · rw [Finset.mem_range]
      have hle : Nat.log 2 x + 1 ≤ M := Finset.le_sup (f := fun y => Nat.log 2 y + 1) hxT
      omega
    · rw [Finset.mem_inter, Finset.mem_Ico]
      exact ⟨hxT, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) x⟩
  have hnonneg : ∀ x : ℕ, 0 ≤ (log (x : ℝ)) ^ 2 / (x : ℝ) := fun x =>
    div_nonneg (sq_nonneg _) (Nat.cast_nonneg x)
  have hdisj : ((Finset.range M : Set ℕ)).PairwiseDisjoint
      (fun j => T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))) := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro x hxi hxj
    have ⟨hi1, hi2⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hxi).2
    have ⟨hj1, hj2⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hxj).2
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : 2 ^ (i + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hlt
      omega
    · have : 2 ^ (j + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hgt
      omega
  have hle_biUnion : ∑ x ∈ Tpos, (log (x : ℝ)) ^ 2 / x ≤
      ∑ j ∈ Finset.range M, ∑ x ∈ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (log (x : ℝ)) ^ 2 / x := by
    calc ∑ x ∈ Tpos, (log (x : ℝ)) ^ 2 / x
        ≤ ∑ x ∈ (Finset.range M).biUnion (fun j => T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))),
            (log (x : ℝ)) ^ 2 / x := Finset.sum_le_sum_of_subset_of_nonneg hsub_biUnion (fun x _ _ => hnonneg x)
      _ = ∑ j ∈ Finset.range M, ∑ x ∈ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (log (x : ℝ)) ^ 2 / x :=
          Finset.sum_biUnion hdisj
  have hblock : ∀ j : ℕ,
      ∑ x ∈ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (log (x : ℝ)) ^ 2 / x ≤
        K * (log 2) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
    intro j
    have h2j_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hterm : ∀ x ∈ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
        (log (x : ℝ)) ^ 2 / x ≤ (((j : ℝ) + 1) * log 2) ^ 2 / (2 : ℝ) ^ j := by
      intro x hx
      have ⟨hlo, hhi⟩ := Finset.mem_Ico.mp (Finset.mem_inter.mp hx).2
      have hx_ge : (2 : ℝ) ^ j ≤ (x : ℝ) := by exact_mod_cast hlo
      have hx_pos : (0 : ℝ) < (x : ℝ) := lt_of_lt_of_le h2j_pos hx_ge
      have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
        linarith
      have hx_le : (x : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by exact_mod_cast hhi.le
      have hlog_nonneg : 0 ≤ log (x : ℝ) := log_nonneg hx_ge1
      have hlog_le : log (x : ℝ) ≤ ((j : ℝ) + 1) * log 2 := by
        calc log (x : ℝ) ≤ log ((2 : ℝ) ^ (j + 1)) := log_le_log hx_pos hx_le
          _ = ((j + 1 : ℕ) : ℝ) * log 2 := log_pow 2 (j + 1)
          _ = ((j : ℝ) + 1) * log 2 := by push_cast; ring
      have hsq : (log (x : ℝ)) ^ 2 ≤ (((j : ℝ) + 1) * log 2) ^ 2 :=
        pow_le_pow_left₀ hlog_nonneg hlog_le 2
      calc (log (x : ℝ)) ^ 2 / x
          ≤ (((j : ℝ) + 1) * log 2) ^ 2 / x := div_le_div_of_nonneg_right hsq hx_pos.le
        _ ≤ (((j : ℝ) + 1) * log 2) ^ 2 / (2 : ℝ) ^ j :=
            div_le_div_of_nonneg_left (sq_nonneg _) h2j_pos hx_ge
    have hcard_bd : ((T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) ≤
        K * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 4 :=
      (le_div_iff₀ (pow_pos hj1_pos 4)).mpr (hT j)
    calc ∑ x ∈ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (log (x : ℝ)) ^ 2 / x
        ≤ ∑ _x ∈ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)),
            (((j : ℝ) + 1) * log 2) ^ 2 / (2 : ℝ) ^ j := Finset.sum_le_sum hterm
      _ = ((T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1))).card : ℝ) *
            ((((j : ℝ) + 1) * log 2) ^ 2 / (2 : ℝ) ^ j) := by simp
      _ ≤ (K * (2 : ℝ) ^ j / ((j : ℝ) + 1) ^ 4) *
            ((((j : ℝ) + 1) * log 2) ^ 2 / (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hcard_bd (div_nonneg (sq_nonneg _) h2j_pos.le)
      _ = K * (log 2) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) := by
          field_simp [h2j_pos.ne', hj1_pos.ne']
  calc ∑ x ∈ Tpos, (log (x : ℝ)) ^ 2 / x
      ≤ ∑ j ∈ Finset.range M, ∑ x ∈ T ∩ Finset.Ico (2 ^ j) (2 ^ (j + 1)), (log (x : ℝ)) ^ 2 / x :=
        hle_biUnion
    _ ≤ ∑ j ∈ Finset.range M, K * (log 2) ^ 2 * (1 / ((j : ℝ) + 1) ^ 2) :=
        Finset.sum_le_sum fun j _ => hblock j
    _ = K * (log 2) ^ 2 * ∑ j ∈ Finset.range M, 1 / ((j : ℝ) + 1) ^ 2 := by
        rw [← Finset.mul_sum]
    _ ≤ K * (log 2) ^ 2 * 2 :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le_two M) (mul_nonneg hK (sq_nonneg _))
    _ = 2 * K * (log 2) ^ 2 := by ring

end OMA.P_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2.H2 :=
  OMA.P_Erdos142_erdos_142_variants_lower_R41_H1_R1_H1_R2_H2.main_proof
