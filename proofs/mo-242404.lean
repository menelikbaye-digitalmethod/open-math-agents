import OMAStatements.S_mo_242404
import Mathlib

open OMA.S_mo_242404

namespace OMA.P_mo_242404

private lemma abs_det_unimod (U : Unimod) : |(U : Mat).det| = 1 := by
  have h : (U : Mat).det * ((U⁻¹ : Unimod) : Mat).det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
  have hu : IsUnit (U : Mat).det := ⟨⟨_, _, h, by rw [mul_comm]; exact h⟩, rfl⟩
  rcases Int.isUnit_iff.mp hu with h1 | h1 <;> simp [h1]

private def mkUnimod (x y p q : ℤ) (h : p * x + q * y = 1) : Unimod where
  val := !![x, -q; y, p]
  inv := !![p, q; -y, x]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith

private def flipSign : Unimod where
  val := !![1, 0; 0, -1]
  inv := !![1, 0; 0, -1]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private def shear (k : ℤ) : Unimod where
  val := !![1, 0; -k, 1]
  inv := !![1, 0; k, 1]
  val_inv := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  inv_val := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma exists_col_hnf (M : Mat) (hdet : M.det ≠ 0) :
    ∃ V : Unimod,
      let H := M * (V : Mat)
      0 < H 0 0 ∧ H 0 1 = 0 ∧ 0 < H 1 1 ∧ 0 ≤ H 1 0 ∧ H 1 0 < H 1 1 ∧
        H 0 0 * H 1 1 = |M.det| := by
  let g : ℤ := (Int.gcd (M 0 0) (M 0 1) : ℤ)
  have hg_pos : 0 < g := by
    have hne : Int.gcd (M 0 0) (M 0 1) ≠ 0 := by
      intro h0
      rw [Int.gcd_eq_zero_iff] at h0
      apply hdet
      simp [Matrix.det_fin_two, h0.1, h0.2]
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
  obtain ⟨p, hp⟩ := Int.gcd_dvd_left (M 0 0) (M 0 1)
  obtain ⟨q, hq⟩ := Int.gcd_dvd_right (M 0 0) (M 0 1)
  have hp' : M 0 0 = g * p := hp
  have hq' : M 0 1 = g * q := hq
  let x : ℤ := Int.gcdA (M 0 0) (M 0 1)
  let y : ℤ := Int.gcdB (M 0 0) (M 0 1)
  have hbez : g = M 0 0 * x + M 0 1 * y := Int.gcd_eq_gcd_ab (M 0 0) (M 0 1)
  have hpxqy : p * x + q * y = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hg_pos)
    linear_combination -hbez - x * hp' - y * hq'
  let V₁ : Unimod := mkUnimod x y p q hpxqy
  let M₁ : Mat := M * (V₁ : Mat)
  have hM₁00 : M₁ 0 0 = g := by
    change (M * !![x, -q; y, p]) 0 0 = g
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linarith
  have hM₁01 : M₁ 0 1 = 0 := by
    change (M * !![x, -q; y, p]) 0 1 = 0
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination -q * hp' + p * hq'
  have hM₁det : M₁.det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hdet (by intro h0; have := abs_det_unimod V₁; simp [h0] at this)
  have hM₁11_ne : M₁ 1 1 ≠ 0 := by
    intro h0
    apply hM₁det
    simp [Matrix.det_fin_two, hM₁01, h0]
  let V₂ : Unimod := if 0 < M₁ 1 1 then 1 else flipSign
  let M₂ : Mat := M₁ * (V₂ : Mat)
  have hM₂ : 0 < M₂ 0 0 ∧ M₂ 0 1 = 0 ∧ 0 < M₂ 1 1 := by
    by_cases hpos : 0 < M₁ 1 1
    · have hM₂eq : M₂ = M₁ := by simp [M₂, V₂, hpos]
      rw [hM₂eq, hM₁00]
      exact ⟨hg_pos, hM₁01, hpos⟩
    · have hneg : M₁ 1 1 < 0 := lt_of_le_of_ne (not_lt.mp hpos) hM₁11_ne
      have hM₂eq : M₂ = M₁ * !![1, 0; 0, -1] := by simp [M₂, V₂, hpos, flipSign]
      rw [hM₂eq]
      refine ⟨?_, ?_, ?_⟩
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hM₁00, hg_pos]
      · simp [Matrix.mul_apply, Fin.sum_univ_two, hM₁01]
      · simp [Matrix.mul_apply, Fin.sum_univ_two]
        linarith
  let k : ℤ := M₂ 1 0 / M₂ 1 1
  let V₃ : Unimod := shear k
  refine ⟨V₁ * V₂ * V₃, ?_⟩
  have hH_eq : M * ((V₁ * V₂ * V₃ : Unimod) : Mat) = M₂ * !![1, 0; -k, 1] := by
    simp [M₂, M₁, V₃, shear, Matrix.mul_assoc]
  have hH00 : (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 0 0 = M₂ 0 0 := by
    rw [hH_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM₂.2.1]
  have hH01 : (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 0 1 = 0 := by
    rw [hH_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hM₂.2.1]
  have hH11 : (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 1 1 = M₂ 1 1 := by
    rw [hH_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hH10 : (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 1 0 = M₂ 1 0 % M₂ 1 1 := by
    rw [hH_eq]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    have hdiv := Int.mul_ediv_add_emod (M₂ 1 0) (M₂ 1 1)
    linarith [hdiv]
  refine ⟨?_, hH01, ?_, ?_, ?_, ?_⟩
  · rw [hH00]; exact hM₂.1
  · rw [hH11]; exact hM₂.2.2
  · rw [hH10]; exact Int.emod_nonneg _ (ne_of_gt hM₂.2.2)
  · rw [hH10, hH11]; exact Int.emod_lt_of_pos _ hM₂.2.2
  · have hdetH : (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)).det =
        (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 0 0 *
        (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 1 1 := by
      rw [Matrix.det_fin_two, hH01, zero_mul, sub_zero]
    have hpos_prod : 0 < (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 0 0 *
        (M * ((V₁ * V₂ * V₃ : Unimod) : Mat)) 1 1 := by
      rw [hH00, hH11]
      exact mul_pos hM₂.1 hM₂.2.2
    rw [← abs_of_pos hpos_prod, ← hdetH, Matrix.det_mul, abs_mul,
      abs_det_unimod (V₁ * V₂ * V₃), mul_one]

private lemma measure_nonneg {d : ℕ} (a : ℂ) (z : Fin d → ℂ) (C : Mat) :
    0 ≤ S_mo_242404.measure a z C :=
  mul_nonneg (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ => le_trans (norm_nonneg _) (le_max_left _ _))

end OMA.P_mo_242404

theorem OMA.solution : type_of% @OMA.S_mo_242404.main := by
  intro d _ a _ z _ B hB
  have hBdet_pos : (0 : ℝ) < ((|B.det| : ℤ) : ℝ) := by
    exact_mod_cast lt_trans zero_lt_one hB
  have hK_pos : (0 : ℝ) < ((|B.det| : ℤ) : ℝ) ^ d := pow_pos hBdet_pos d
  have hbdd : BddBelow (Set.range fun U : Unimod => S_mo_242404.measure a z (B * (U : Mat))) :=
    ⟨0, by rintro _ ⟨U, rfl⟩; exact OMA.P_mo_242404.measure_nonneg a z _⟩
  rw [← div_le_iff₀' hK_pos]
  apply le_ciInf
  intro U
  rw [div_le_iff₀' hK_pos]
  let M : Mat := ((U⁻¹ : Unimod) : Mat) * B
  have hMdet_abs : |M.det| = |B.det| := by
    rw [Matrix.det_mul, abs_mul, OMA.P_mo_242404.abs_det_unimod U⁻¹, one_mul]
  have hMdet_ne : M.det ≠ 0 := by
    intro h0
    have : |B.det| = 0 := by rw [← hMdet_abs, h0, abs_zero]
    linarith
  obtain ⟨V, h00, h01, h11, h10_nn, h10_lt, hprod⟩ :=
    OMA.P_mo_242404.exists_col_hnf M hMdet_ne
  set H : Mat := M * (V : Mat)
  have hUH : (U : Mat) * H = B * (V : Mat) := by
    simp [H, M, ← Matrix.mul_assoc]
  have hcol0_bound : H 0 0 + H 1 0 ≤ |B.det| := by nlinarith
  have hcol1_bound : H 1 1 ≤ |B.det| := by nlinarith
  have hmeas_le :
      S_mo_242404.measure a z (B * (V : Mat)) ≤
        ((|B.det| : ℤ) : ℝ) ^ d * S_mo_242404.measure a z ((1 : Mat) * (U : Mat)) := by
    simp only [S_mo_242404.measure, one_mul]
    rw [← mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg a)
    have hprod_eq :
        ((|B.det| : ℤ) : ℝ) ^ d *
          ∏ i : Fin d, max ‖((U : Mat) 0 0 : ℂ) - z i * ((U : Mat) 1 0 : ℂ)‖
                           ‖((U : Mat) 0 1 : ℂ) - z i * ((U : Mat) 1 1 : ℂ)‖ =
        ∏ i : Fin d, (((|B.det| : ℤ) : ℝ) *
          max ‖((U : Mat) 0 0 : ℂ) - z i * ((U : Mat) 1 0 : ℂ)‖
              ‖((U : Mat) 0 1 : ℂ) - z i * ((U : Mat) 1 1 : ℂ)‖) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    refine Finset.prod_le_prod (fun i _ => le_trans (norm_nonneg _) (le_max_left _ _)) ?_
    intro i _
    set u₀ : ℂ := ((U : Mat) 0 0 : ℂ) - z i * ((U : Mat) 1 0 : ℂ)
    set u₁ : ℂ := ((U : Mat) 0 1 : ℂ) - z i * ((U : Mat) 1 1 : ℂ)
    set m : ℝ := max ‖u₀‖ ‖u₁‖
    have hm_nn : 0 ≤ m := le_trans (norm_nonneg u₀) (le_max_left _ _)
    have hBV0 : ((B * (V : Mat)) 0 0 : ℂ) - z i * ((B * (V : Mat)) 1 0 : ℂ) =
        (H 0 0 : ℂ) * u₀ + (H 1 0 : ℂ) * u₁ := by
      rw [← hUH]
      simp [u₀, u₁, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have hBV1 : ((B * (V : Mat)) 0 1 : ℂ) - z i * ((B * (V : Mat)) 1 1 : ℂ) =
        (H 1 1 : ℂ) * u₁ := by
      rw [← hUH]
      simp [u₁, Matrix.mul_apply, Fin.sum_univ_two, h01]
      ring
    refine max_le ?_ ?_
    · rw [hBV0]
      calc
        ‖(H 0 0 : ℂ) * u₀ + (H 1 0 : ℂ) * u₁‖
            ≤ ‖(H 0 0 : ℂ) * u₀‖ + ‖(H 1 0 : ℂ) * u₁‖ := norm_add_le _ _
        _ = (H 0 0 : ℝ) * ‖u₀‖ + (H 1 0 : ℝ) * ‖u₁‖ := by
              rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_intCast,
                abs_of_nonneg (by exact_mod_cast le_of_lt h00),
                abs_of_nonneg (by exact_mod_cast h10_nn)]
        _ ≤ (H 0 0 : ℝ) * m + (H 1 0 : ℝ) * m := by
              gcongr
              · exact le_max_left _ _
              · exact le_max_right _ _
        _ = ((H 0 0 + H 1 0 : ℤ) : ℝ) * m := by push_cast; ring
        _ ≤ ((|B.det| : ℤ) : ℝ) * m := by gcongr
    · rw [hBV1]
      calc
        ‖(H 1 1 : ℂ) * u₁‖
            = (H 1 1 : ℝ) * ‖u₁‖ := by
              rw [norm_mul, Complex.norm_intCast,
                abs_of_nonneg (by exact_mod_cast le_of_lt h11)]
        _ ≤ (H 1 1 : ℝ) * m := by
              gcongr
              exact le_max_right _ _
        _ ≤ ((|B.det| : ℤ) : ℝ) * m := by gcongr
  exact le_trans (ciInf_le hbdd V) hmeas_le
