import OMAStatements.S_mse_2077302
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open OMA.S_mse_2077302 MeasureTheory Set

private noncomputable def sellerValue (w : ℝ) : ℝ :=
  if w = 0 ∨ w = 1 then 2 else 0

private noncomputable def seller (w : ℝ) : Option ℝ := some (sellerValue w)

private noncomputable def buyer (v : ℝ) : Option ℝ :=
  if v = 2 then some 0 else none

private lemma seller_bounds (w : ℝ) : 0 ≤ sellerValue w ∧ sellerValue w ≤ 2 := by
  unfold sellerValue
  split <;> norm_num

private lemma seller_objective (x w : ℝ) : Gs 2 4 1 buyer x w = 0 := by
  unfold Gs
  rw [intervalIntegral.integral_zero_ae, mul_zero]
  filter_upwards [volume.ae_ne (2 : ℝ)] with v hv _
  simp [buyer, hv]

private lemma buyer_objective {y v : ℝ} (hy : 0 ≤ y) (hv : v ≤ 2) :
    Gc 1 4 1 seller y v = 0 := by
  unfold Gc
  rw [intervalIntegral.integral_zero_ae, mul_zero]
  filter_upwards with w _
  have hpayoff : sellerValue w + v - 4 - y ≤ 0 := by
    linarith [(seller_bounds w).2]
  simp [seller, max_eq_right hpayoff]

private lemma seller_feasible {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1) :
    FeasibleX 2 4 1 buyer w := by
  refine ⟨2, by norm_num, 2, by norm_num, 0, by simp [buyer], by norm_num, ?_⟩
  linarith [hw.2]

private lemma buyer_feasible {v : ℝ} (hv : v ≤ 2) :
    FeasibleY 1 4 1 seller v ↔ v = 2 := by
  constructor
  · rintro ⟨y, hy, w, _, x, hx, _, hupper⟩
    have hx' : sellerValue w = x := by simpa [seller] using hx
    linarith [(seller_bounds w).2]
  · rintro rfl
    refine ⟨0, by norm_num, 0, by norm_num, 2, ?_, by norm_num, by norm_num⟩
    simp [seller, sellerValue]

private lemma counterexample_solution : IsSolution 2 1 4 1 seller buyer := by
  constructor
  · intro w hw
    constructor
    · exact fun h => (h (seller_feasible hw)).elim
    · intro _
      refine ⟨sellerValue w, (seller_bounds w).1, rfl, fun x _ => ?_⟩
      rw [seller_objective, seller_objective]
  · intro v hv
    have hfeas := buyer_feasible hv.2
    constructor
    · intro h
      exact if_neg (fun he => h (hfeas.mpr he))
    · intro h
      refine ⟨0, le_rfl, if_pos (hfeas.mp h), fun y hy => ?_⟩
      rw [buyer_objective hy hv.2, buyer_objective le_rfl hv.2]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_2077302.main) := by
  intro h
  obtain ⟨a, b, c, d, hs, _⟩ := h 2 1 4 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) seller buyer counterexample_solution
  have hzero := hs 0 (by norm_num) (sellerValue 0) rfl
  have hone := hs 1 (by norm_num) (sellerValue 1) rfl
  have hmid := hs (1 / 2) (by norm_num) (sellerValue (1 / 2)) rfl
  norm_num [sellerValue] at hzero hone hmid
  have affine_value {z : ℝ} (hz : 2 = max z 0) : z = 2 := by
    rcases le_total 0 z with hpos | hneg
    · rwa [max_eq_left hpos, eq_comm] at hz
    · rw [max_eq_right hneg] at hz
      norm_num at hz
  linarith [affine_value hzero, affine_value hone]
