import OMAStatements.S_mo_395107
import Mathlib
open OMA.S_mo_395107 MeasureTheory
namespace Counterexample395107
noncomputable def T : Dist := (SchwartzMap.integralCLM ℝ volume).comp (SchwartzMap.smulLeftCLM ℝ (id : ℝ → ℝ))
private noncomputable def b : ContDiffBump (0 : ℝ) := ⟨1/2, 1, by norm_num, by norm_num⟩
noncomputable def p : Test := b.hasCompactSupport.toSchwartzMap b.contDiff
noncomputable def q (x : ℝ) : Test := (b.hasCompactSupport.comp_homeomorph (Homeomorph.subRight x)).toSchwartzMap (b.contDiff.comp (contDiff_id.sub contDiff_const))
private lemma eval_q (x : ℝ) : T (q x) = (∫ y : ℝ, y * b y) + x * (∫ y : ℝ, b y) := by
  rw [T, ContinuousLinearMap.comp_apply, SchwartzMap.integralCLM_apply, SchwartzMap.smulLeftCLM_apply Function.HasTemperateGrowth.id]
  change (∫ y : ℝ, y * b (y-x)) = _
  calc
    _ = ∫ y : ℝ, ((fun z : ℝ => z * b z + x * b z) (y-x)) := by congr 1; ext y; dsimp; ring
    _ = ∫ y : ℝ, y * b y + x * b y := integral_sub_right_eq_self (μ := volume) (fun z : ℝ => z * b z + x * b z) x
    _ = _ := by
      rw [integral_add, integral_const_mul]
      · exact (continuous_id.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
      · exact (continuous_const.mul b.continuous).integrable_of_hasCompactSupport b.hasCompactSupport.mul_left
private lemma unbounded (L : ℝ) : ∃ x, L < T (q x) := by
  have h : 0 < ∫ y : ℝ, b y := b.integral_pos
  refine ⟨(L + 1 - (∫ y : ℝ, y * b y)) / (∫ y : ℝ, b y), ?_⟩
  rw [eval_q, div_mul_cancel₀ _ h.ne']; linarith
private lemma notHolder (a : ℝ) : ¬ NegHolder a T := by
  rintro ⟨r, -, C, -, h⟩
  let M := ∑ k ∈ Finset.range (r+1), (SchwartzMap.seminorm ℝ 0 k) p
  obtain ⟨x,hx⟩ := unbounded (C*M)
  have hs : Function.support p ⊆ Set.Icc (-1) 1 := by
    change Function.support (⇑b) ⊆ _
    rw [b.support_eq]; intro y hy; change dist y 0 < 1 at hy
    rw [Real.dist_eq, sub_zero, abs_lt] at hy; exact ⟨hy.1.le,hy.2.le⟩
  have hd (k : ℕ) (hk : k ≤ r) (y : ℝ) : ‖iteratedDeriv k p y‖ ≤ M := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ p k y).trans ?_
    exact Finset.single_le_sum (f := fun j => (SchwartzMap.seminorm ℝ 0 j) p) (fun j _ => apply_nonneg _ _) (Finset.mem_range.mpr (by omega))
  have H := h p (q x) x 1 M zero_lt_one le_rfl hs hd (by intro y; simp; rfl)
  simp only [Real.one_rpow, mul_one] at H
  exact (not_lt_of_ge ((le_abs_self _).trans H)) hx
end Counterexample395107
open Counterexample395107
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_395107.main) := by
  intro h
  let i := (ContinuousLinearMap.id ℝ ℝ).smulRight T
  have hn : T ≠ 0 := by
    obtain ⟨x,hx⟩ := unbounded 0
    intro e; simp [e] at hx
  have hi : Function.Injective i := smul_left_injective ℝ hn
  have hc : IsCompactOperator i := by
    refine ⟨i '' Metric.closedBall 0 1, (isCompact_closedBall _ _).image i.continuous, Filter.mem_of_superset (Metric.closedBall_mem_nhds _ zero_lt_one) (Set.subset_preimage_image _ _)⟩
  obtain ⟨a, -, ha⟩ := h ℝ i hi hc
  apply notHolder a
  simpa [i] using ha 1
