import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1

/-! Converts the integer multiplicity estimate to a bound for the sum of reciprocal fiber sizes. -/

open Filter
open scoped EuclideanGeometry Finset

namespace OMA.SqrtLog604

lemma reciprocal_sum {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    (∑ y ∈ s, ((s.filter (fun z => f z = f y)).card : ℝ)⁻¹) = ((s.image f).card : ℝ) := by
  let w := fun d => ((s.filter (fun z => f z = d)).card : ℝ)⁻¹
  change ∑ y ∈ s, w (f y) = _
  rw [Finset.sum_comp]
  calc
    _ = ∑ _d ∈ s.image f, (1 : ℝ) := by
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hd
      have hpos := Finset.card_pos.mpr
        (show (s.filter (fun z => f z = f y)).Nonempty from
          ⟨y, Finset.mem_filter.mpr ⟨hy, rfl⟩⟩)
      simp [w, nsmul_eq_mul, hpos.ne']
    _ = _ := by simp

lemma log_estimates (n : ℕ) (hn : 4 ≤ n) :
    (Nat.log 2 n : ℝ) ≤ 2 * Real.log n ∧ 1 ≤ Real.log n := by
  have hpow : (2 : ℝ) ^ Nat.log 2 n ≤ (n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  constructor
  · linarith [mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (α := ℝ) (Nat.log 2 n))]
  · have hfour := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
        (by exact_mod_cast hn : (4 : ℝ) ≤ (n : ℝ))
    rw [Real.log_four_eq] at hfour
    linarith

end OMA.SqrtLog604

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H1 := by
  classical
  intro P
  rintro ⟨A, hA, h⟩
  have hrootA : 0 < Real.sqrt (3 * (A : ℝ)) := by positivity
  refine ⟨(Real.sqrt (3 * (A : ℝ)))⁻¹, inv_pos.mpr hrootA, ?_⟩
  filter_upwards [h, eventually_ge_atTop (4 : ℕ)] with n hn hfour
  intro B hP hlight
  obtain ⟨hlog, hone⟩ := SqrtLog604.log_estimates n hfour
  have cutoff (m : ℕ) (hm : 2 * m ^ 2 ≤ Nat.log 2 n) : (m : ℝ) ≤ Real.sqrt (Real.log n) := by
    have hr : 2 * (m : ℝ) ^ 2 ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hm
    apply Real.le_sqrt_of_sq_le
    linarith
  have hbound := hn B hP (by
    intro x hx
    apply le_trans _ (hlight x hx)
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    exact Finset.monotone_filter_right _ (fun y _ hy => cutoff _ hy))
  let D := ∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card
  have hcast : (n : ℝ) ^ 4 ≤ (A : ℝ) * ((Nat.log 2 n : ℝ) + 1) * (D : ℝ) ^ 2 := by
    exact_mod_cast hbound
  have hroot : 0 < Real.sqrt (Real.log n) := Real.sqrt_pos.2 (by linarith)
  have hsquare : ((n : ℝ) ^ 2) ^ 2 ≤
      ((Real.sqrt (3 * (A : ℝ)) * Real.sqrt (Real.log n)) * (D : ℝ)) ^ 2 := by
    calc
      _ = (n : ℝ) ^ 4 := by ring
      _ ≤ _ := hcast
      _ ≤ (A : ℝ) * (3 * Real.log n) * (D : ℝ) ^ 2 := by
        gcongr
        linarith
      _ = _ := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 3 * (A : ℝ)),
          Real.sq_sqrt (by linarith : 0 ≤ Real.log n)]
        ring
  calc
    _ ≤ (D : ℝ) := by
      rw [inv_mul_eq_div, div_div, div_le_iff₀ (mul_pos hrootA hroot), mul_comm (D : ℝ)]
      exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsquare
    _ = _ := by simp [D, SqrtLog604.reciprocal_sum]
