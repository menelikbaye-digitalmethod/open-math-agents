import OMAStatements.S_oeis_a024812
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

open OMA.S_oeis_a024812

private lemma nonneg_of_deriv {f f' : ℝ → ℝ} {x : ℝ} (hx : 0 ≤ x)
    (hf : ∀ t, HasDerivAt f (f' t) t) (h0 : 0 ≤ f 0) (hd : ∀ t, 0 ≤ t → 0 ≤ f' t) : 0 ≤ f x := by
  have hm : MonotoneOn f (Set.Icc 0 x) := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t _ => (hf t).continuousAt.continuousWithinAt)
    (fun t _ => (hf t).differentiableAt.differentiableWithinAt)
    (fun t ht => by rw [(hf t).deriv]; exact hd t (interior_subset ht).1)
  exact h0.trans (hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx)

private lemma cos_ge {x : ℝ} (hx : 0 ≤ x) : 1 - x ^ 2 / 2 ≤ Real.cos x := by
  have h := nonneg_of_deriv (f := fun u => Real.cos u - (1 - u ^ 2 / 2)) (f' := fun t => -Real.sin t + t) hx
    (fun t => ((Real.hasDerivAt_cos t).sub ((hasDerivAt_const t (1 : ℝ)).sub
      ((hasDerivAt_pow 2 t).div_const 2))).congr_deriv (by norm_num))
    (by simp) (fun t ht => by linarith [Real.sin_le ht])
  linarith

private lemma sin_ge {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := nonneg_of_deriv (f := fun u => Real.sin u - (u - u ^ 3 / 6)) (f' := fun t => Real.cos t - (1 - t ^ 2 / 2)) hx
    (fun t => ((Real.hasDerivAt_sin t).sub ((hasDerivAt_id' t).sub
      ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by norm_num; ring))
    (by simp) (fun t ht => by linarith [cos_ge ht])
  linarith

private lemma cos_le {x : ℝ} (hx : 0 ≤ x) : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := nonneg_of_deriv (f := fun u => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
    (f' := fun t => Real.sin t - (t - t ^ 3 / 6)) hx
    (fun t => ((((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub (Real.hasDerivAt_cos t)).congr_deriv (by norm_num; ring))
    (by simp) (fun t ht => by linarith [sin_ge ht])
  linarith

private lemma sin_le {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := nonneg_of_deriv (f := fun u => u - u ^ 3 / 6 + u ^ 5 / 120 - Real.sin u)
    (f' := fun t => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) hx
    (fun t => ((((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub (Real.hasDerivAt_sin t)).congr_deriv (by norm_num; ring))
    (by simp) (fun t ht => by linarith [cos_le ht])
  linarith

private noncomputable def cotVal (m : ℕ) : ℝ :=
  Real.cos (Real.pi / (2 * (m : ℝ))) / Real.sin (Real.pi / (2 * (m : ℝ)))

private lemma cot_anti {x y : ℝ} (hx0 : 0 < x) (hxy : x < y) (hy : y ≤ Real.pi / 2) :
    Real.cos y / Real.sin y < Real.cos x / Real.sin x := by
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 (by linarith [Real.pi_pos])
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  rw [div_lt_div_iff₀ hsy hsx]
  have hpos : 0 < Real.sin (y - x) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  linarith [Real.sin_sub y x]

private def tab : List ℕ :=
  [0, 0, 1, 1, 2, 3, 3, 4, 5, 5, 6, 6, 7, 8, 8, 9, 10, 10, 11, 12, 12, 13, 13, 14, 15, 15,
   16, 17, 17, 18, 19, 19, 20, 20, 21, 22, 22, 23, 24, 24, 25, 26, 26, 27, 27, 28, 29, 29,
   30, 31, 31, 32, 33, 33, 34, 35]

private def pLo : ℤ := 314159
private def pHi : ℤ := 314160

private def checkRow (m : ℕ) : Bool :=
  let n : ℤ := tab.getD m 0
  let D : ℤ := 200000 * m
  decide (n * (120 * D ^ 4 * pHi - 20 * D ^ 2 * pHi ^ 3 + pHi ^ 5) ≤ 60 * D ^ 3 * (2 * D ^ 2 - pHi ^ 2) ∧
    24 * D ^ 4 - 12 * D ^ 2 * pLo ^ 2 + pLo ^ 4 < 4 * D * (n + 1) * (6 * D ^ 2 * pLo - pLo ^ 3))

private lemma checkAll : ∀ m ∈ Finset.Icc 3 55, checkRow m = true := by decide

private lemma floor_cotVal_eq {m : ℕ} (hm1 : 1 ≤ m) (hm55 : m ≤ 55) :
    ⌊cotVal m⌋ = (tab.getD m 0 : ℤ) := by
  by_cases h1 : m = 1
  · subst h1; simp [cotVal, Real.cos_pi_div_two, tab]
  · by_cases h2 : m = 2
    · subst h2
      have : cotVal 2 = 1 := by
        unfold cotVal; rw [show Real.pi / (2 * ((2 : ℕ) : ℝ)) = Real.pi / 4 by push_cast; ring,
          Real.cos_pi_div_four, Real.sin_pi_div_four, div_self (by positivity)]
      rw [this]; norm_num [tab]
    · have hm3 : 3 ≤ m := by omega
      have hchk := checkAll m (Finset.mem_Icc.mpr ⟨hm3, hm55⟩)
      simp only [checkRow, decide_eq_true_eq] at hchk
      set n := tab.getD m 0
      set D : ℝ := 200000 * (m : ℝ)
      have hmR : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      have hD : 0 < D := by dsimp [D]; positivity
      set xl : ℝ := (pLo : ℝ) / D
      set xh : ℝ := (pHi : ℝ) / D
      have hxl_pos : 0 < xl := by dsimp [xl, pLo]; positivity
      have hxl_lt : xl < Real.pi / (2 * m) := by
        have hlo : (3.14159 : ℝ) < Real.pi := by linarith [Real.pi_gt_d6]
        have : xl = 3.14159 / (2 * m) := by dsimp [xl, pLo, D]; field_simp; norm_num
        rw [this]; exact div_lt_div_of_pos_right hlo (by positivity)
      have hxh_gt : Real.pi / (2 * m) < xh := by
        have hhi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
        have : xh = 3.1416 / (2 * m) := by dsimp [xh, pHi, D]; field_simp; norm_num
        rw [this]; exact div_lt_div_of_pos_right hhi (by positivity)
      have hxh_le : xh ≤ Real.pi / 2 := by
        have : xh = 3.1416 / (2 * m) := by dsimp [xh, pHi, D]; field_simp; norm_num
        rw [this]
        have hle : (3.1416 : ℝ) / (2 * m) ≤ 3.1416 / 6 :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
        linarith [Real.pi_gt_three]
      have hcot_lo : Real.cos xh / Real.sin xh < cotVal m := cot_anti (by linarith) hxh_gt hxh_le
      have hcot_hi : cotVal m < Real.cos xl / Real.sin xl := cot_anti hxl_pos hxl_lt (by linarith)
      have hsxh : 0 < Real.sin xh := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
      have hsxl : 0 < Real.sin xl := Real.sin_pos_of_pos_of_lt_pi hxl_pos (by linarith [Real.pi_pos])
      have hloR : (n : ℝ) * (xh - xh ^ 3 / 6 + xh ^ 5 / 120) ≤ 1 - xh ^ 2 / 2 := by
        have h1 : (n : ℝ) * (120 * D ^ 4 * pHi - 20 * D ^ 2 * (pHi : ℝ) ^ 3 + (pHi : ℝ) ^ 5) ≤
            60 * D ^ 3 * (2 * D ^ 2 - (pHi : ℝ) ^ 2) := by
          simpa [D] using (Int.cast_le (R := ℝ)).mpr hchk.1
        rw [← sub_nonneg]
        have heq : (1 - xh ^ 2 / 2) - (n : ℝ) * (xh - xh ^ 3 / 6 + xh ^ 5 / 120) =
            (60 * D ^ 3 * (2 * D ^ 2 - (pHi : ℝ) ^ 2) -
              (n : ℝ) * (120 * D ^ 4 * pHi - 20 * D ^ 2 * (pHi : ℝ) ^ 3 + (pHi : ℝ) ^ 5)) / (120 * D ^ 5) := by
          dsimp [xh]; field_simp; ring
        rw [heq]; exact div_nonneg (by linarith) (by positivity)
      have hhiR : 1 - xl ^ 2 / 2 + xl ^ 4 / 24 < ((n : ℝ) + 1) * (xl - xl ^ 3 / 6) := by
        have h2 : 24 * D ^ 4 - 12 * D ^ 2 * (pLo : ℝ) ^ 2 + (pLo : ℝ) ^ 4 <
            4 * D * ((n : ℝ) + 1) * (6 * D ^ 2 * pLo - (pLo : ℝ) ^ 3) := by
          simpa [D] using (Int.cast_lt (R := ℝ)).mpr hchk.2
        rw [← sub_pos]
        have heq : ((n : ℝ) + 1) * (xl - xl ^ 3 / 6) - (1 - xl ^ 2 / 2 + xl ^ 4 / 24) =
            (4 * D * ((n : ℝ) + 1) * (6 * D ^ 2 * pLo - (pLo : ℝ) ^ 3) -
              (24 * D ^ 4 - 12 * D ^ 2 * (pLo : ℝ) ^ 2 + (pLo : ℝ) ^ 4)) / (24 * D ^ 4) := by
          dsimp [xl]; field_simp; ring
        rw [heq]; exact div_pos (by linarith) (by positivity)
      have hge : ((n : ℤ) : ℝ) ≤ cotVal m := by
        have h1 : (n : ℝ) ≤ Real.cos xh / Real.sin xh := by
          rw [le_div_iff₀ hsxh]
          have := mul_le_mul_of_nonneg_left (sin_le (by linarith : 0 ≤ xh)) (Nat.cast_nonneg n)
          linarith [cos_ge (by linarith : 0 ≤ xh)]
        push_cast; linarith
      have hlt : cotVal m < ((n : ℤ) : ℝ) + 1 := by
        have h1 : Real.cos xl / Real.sin xl < (n : ℝ) + 1 := by
          rw [div_lt_iff₀ hsxl]
          have := mul_le_mul_of_nonneg_left (sin_ge hxl_pos.le) (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)
          linarith [cos_le hxl_pos.le]
        push_cast; linarith
      exact Int.floor_eq_iff.mpr ⟨hge, hlt⟩

private lemma floor_cotVal_ge_35 {m : ℕ} (hm : 55 ≤ m) : 35 ≤ ⌊cotVal m⌋ := by
  have h55 : ⌊cotVal 55⌋ = 35 := by simpa [tab] using floor_cotVal_eq (by decide) (by decide : 55 ≤ 55)
  rcases eq_or_lt_of_le hm with rfl | hlt
  · omega
  · have hmR : (55 : ℝ) < m := by exact_mod_cast hlt
    have hmono : cotVal 55 < cotVal m := cot_anti (by positivity)
      (div_lt_div_of_pos_left Real.pi_pos (by positivity) (by push_cast; linarith))
      (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by norm_num))
    have := Int.floor_mono hmono.le; omega

private def preim (n : ℕ) : Finset ℕ := (Finset.Icc 1 54).filter (fun m => tab.getD m 0 = n)

private lemma hasUnique_iff {n : ℕ} (hn : n ≤ 34) :
    HasUniqueCotPreimage n ↔ 1 ≤ n ∧ (preim n).card = 1 := by
  have hmem : ∀ m, m ∈ preim n ↔ 1 ≤ m ∧ ⌊cotVal m⌋ = (n : ℤ) := fun m => by
    simp only [preim, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h54⟩, htab⟩; exact ⟨h1, by rw [floor_cotVal_eq h1 (by omega), htab]⟩
    · rintro ⟨h1, hfl⟩
      have hm54 : m ≤ 54 := by by_contra h; linarith [floor_cotVal_ge_35 (show 55 ≤ m by omega)]
      have := floor_cotVal_eq h1 (by omega); exact ⟨⟨h1, hm54⟩, by omega⟩
  simp only [HasUniqueCotPreimage, Finset.card_eq_one, Finset.ext_iff, Finset.mem_singleton, hmem]
  exact and_congr_right fun _ => exists_congr fun m =>
    ⟨fun ⟨hm, hu⟩ k => ⟨fun hk => hu k hk, fun hk => hk ▸ hm⟩,
     fun h => ⟨(h m).mpr rfl, fun k hk => (h k).mp hk⟩⟩

private lemma a024812_eq {k val : ℕ} (hv : val ≤ 34)
    (hu : 1 ≤ val ∧ (preim val).card = 1)
    (hc : ((Finset.range val).filter fun j => 1 ≤ j ∧ (preim j).card = 1).card = k - 1) :
    a024812 k = val := by
  classical
  have hcnt : Nat.count HasUniqueCotPreimage val = k - 1 := by
    rw [Nat.count_eq_card_filter_range, ← hc]
    congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range]
    exact and_congr_right fun hj => hasUnique_iff (by omega)
  rw [a024812, ← hcnt]
  exact Nat.nth_count ((hasUnique_iff hv).mpr hu)

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a024812.main) := by
  intro h
  have h15 := h 15 (by decide)
  norm_num at h15
  rw [a024812_eq (val := 34) (by decide) (by decide) (by decide),
      a024812_eq (val := 25) (by decide) (by decide) (by decide),
      a024812_eq (val := 32) (by decide) (by decide) (by decide),
      a024812_eq (val := 28) (by decide) (by decide) (by decide)] at h15
  omega
