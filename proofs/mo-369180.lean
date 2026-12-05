import OMAStatements.S_mo_369180
import Mathlib

/-!
Disproof at `f = 0`. Let `φ(t) = max(0, 1 - |t - 1|) - max(0, 1 - |t + 1|)` (`|φ| ≤ 1`,
`φ(±1) = ±1`, support in `[-2, 2]`) and `h_ε(y) = ε φ(y/ε)`, so `‖h_ε‖ ≤ ε` and `h_ε(±ε) = ±ε`.
If `T` had a derivative `D` at `0`, then since `T 0 = 0` and `D` is linear,
`‖T h + T (-h)‖ ≤ ‖T h - D h‖ + ‖T(-h) - D(-h)‖ = o(‖h‖)`; but
`(T h_ε + T (-h_ε))(ε) = h_ε(ε) - h_ε(-ε) = 2ε`.
-/

open OMA.S_mo_369180
open Filter Topology

namespace PF12_mo_369180

noncomputable def φ (t : ℝ) : ℝ := max 0 (1 - |t - 1|) - max 0 (1 - |t + 1|)

theorem φ_cont : Continuous φ := by unfold φ; fun_prop

theorem φ_bound (t : ℝ) : |φ t| ≤ 1 := by
  unfold φ
  have h1 : 0 ≤ max 0 (1 - |t - 1|) := le_max_left _ _
  have h2 : max 0 (1 - |t - 1|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (t - 1)])
  have h3 : 0 ≤ max 0 (1 - |t + 1|) := le_max_left _ _
  have h4 : max 0 (1 - |t + 1|) ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (t + 1)])
  rw [abs_le]
  constructor <;> linarith

theorem φ_zero (t : ℝ) (ht : 2 < |t|) : φ t = 0 := by
  unfold φ
  have a1 : 1 ≤ |t - 1| := by
    have := abs_sub_abs_le_abs_sub t 1
    simp at this
    linarith
  have a2 : 1 ≤ |t + 1| := by
    have := abs_sub_abs_le_abs_sub t (-1)
    simp at this
    linarith
  rw [max_eq_left (by linarith), max_eq_left (by linarith)]
  simp

/-- `h_ε` as an element of `C₀(ℝ)`. -/
noncomputable def hε (ε : ℝ) (hε : 0 < ε) : ZeroAtInftyContinuousMap ℝ ℝ where
  toFun y := ε * φ (y / ε)
  continuous_toFun := by
    have := φ_cont
    fun_prop
  zero_at_infty' := by
    refine tendsto_const_nhds.congr' ?_
    have hK : (Set.Icc (-(2 * ε)) (2 * ε))ᶜ ∈ cocompact ℝ := isCompact_Icc.compl_mem_cocompact
    filter_upwards [hK] with y hy
    have : 2 < |y / ε| := by
      rw [abs_div, abs_of_pos hε, lt_div_iff₀ hε]
      simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hy
      rcases hy with hy | hy
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [φ_zero _ this, mul_zero]

theorem hε_apply (ε : ℝ) (hε0 : 0 < ε) (y : ℝ) : hε ε hε0 y = ε * φ (y / ε) := rfl

theorem hε_norm (ε : ℝ) (hε0 : 0 < ε) : ‖hε ε hε0‖ ≤ ε := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  refine (BoundedContinuousFunction.norm_le hε0.le).2 fun y => ?_
  show ‖ε * φ (y / ε)‖ ≤ ε
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε0]
  nlinarith [φ_bound (y / ε)]

theorem hε_pos (ε : ℝ) (hε0 : 0 < ε) : hε ε hε0 ε = ε := by
  rw [hε_apply, div_self hε0.ne']
  norm_num [φ]

theorem hε_neg (ε : ℝ) (hε0 : 0 < ε) : hε ε hε0 (-ε) = -ε := by
  rw [hε_apply, neg_div, div_self hε0.ne']
  norm_num [φ]

end PF12_mo_369180

open PF12_mo_369180

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_369180.main) := by
  intro H
  have hd := H 0 (by show ContDiff ℝ 1 (fun _ : ℝ => (0 : ℝ)); exact contDiff_const)
  obtain ⟨D, hD⟩ := hd
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at hD
  have hev := hD.def (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set ε := r / 2 with hεdef
  have hε0 : 0 < ε := by positivity
  set h := hε ε hε0
  have hh : ‖h‖ < r := (hε_norm ε hε0).trans_lt (by linarith)
  have hT0 : T 0 = 0 := by
    ext x
    simp [T]
  have e1 := hball (y := h) (by simpa using hh)
  have e2 := hball (y := -h) (by simpa using hh)
  simp only [zero_add, hT0, sub_zero, norm_neg, map_neg] at e1 e2
  have hsum : ‖T h + T (-h)‖ ≤ ‖h‖ := by
    calc ‖T h + T (-h)‖ = ‖(T h - D h) + (T (-h) - -D h)‖ := by congr 1; abel
      _ ≤ ‖T h - D h‖ + ‖T (-h) - -D h‖ := norm_add_le _ _
      _ ≤ 1 / 2 * ‖h‖ + 1 / 2 * ‖h‖ := add_le_add e1 e2
      _ = ‖h‖ := by ring
  have hval : (T h + T (-h)) ε = 2 * ε := by
    simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, T,
      BoundedContinuousFunction.compContinuous_apply]
    simp [h, hε_pos, hε_neg]
    ring
  have hle := BoundedContinuousFunction.norm_coe_le_norm (T h + T (-h)) ε
  rw [hval, Real.norm_eq_abs, abs_of_pos (by positivity)] at hle
  have := hε_norm ε hε0
  linarith
