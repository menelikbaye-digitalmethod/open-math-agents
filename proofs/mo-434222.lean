import OMAStatements.S_mo_434222
import Mathlib

open OMA.S_mo_434222 Filter
open scoped Topology

private noncomputable def scale (n : ℕ) : ℝ := ((n : ℝ) + 1)⁻¹

private lemma scale_pos (n : ℕ) : 0 < scale n := by
  unfold scale
  positivity

private lemma scale_limit : Tendsto scale atTop (𝓝 0) := by
  change Tendsto ((fun r : ℝ => r⁻¹) ∘ (fun n : ℕ => (n : ℝ) + 1)) atTop (𝓝 0)
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right atTop 1 (tendsto_natCast_atTop_atTop (R := ℝ)))

private lemma circle_bound (x : BoundaryCircle) : |x.val.1| ≤ 1 := by
  have h := x.property
  change x.val.1 ^ 2 + x.val.2 ^ 2 = 1 at h
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg x.val.2]

private lemma circle_diff (α : ℝ) (hα0 : 0 ≤ α) (hα : α ≤ 1) (x y : BoundaryCircle) :
    |x.val.1 - y.val.1| ≤ 2 * dist x y ^ α := by
  have hd : |x.val.1 - y.val.1| ≤ dist x y := by
    calc
      |x.val.1 - y.val.1| = dist x.val.1 y.val.1 := by rw [Real.dist_eq]
      _ ≤ max (dist x.val.1 y.val.1) (dist x.val.2 y.val.2) := le_max_left _ _
      _ = dist x.val y.val := by rw [Prod.dist_eq]
      _ = dist x y := rfl
  by_cases h : dist x y ≤ 1
  · have hh : dist x y ≤ dist x y ^ α := by
      calc
        dist x y = dist x y ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg h hα
          (by intro _ hzero; norm_num at hzero)
    linarith [Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) α]
  · have hh : 1 ≤ dist x y ^ α := Real.one_le_rpow (le_of_not_ge h) hα0
    have ht : |x.val.1 - y.val.1| ≤ 2 := by
      have habs := abs_sub x.val.1 y.val.1
      linarith [circle_bound x, circle_bound y]
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_434222.main := by
  intro α hα hα' Z _ _ empty diameter hne N agree hc
  let f (n : ℕ) (_ : BoundaryCircle) := scale n
  let g (n : ℕ) (x : BoundaryCircle) := scale n * x.val.1
  have hf (n : ℕ) : HolderData α (f n) := by
    refine ⟨0, le_rfl, ?_⟩
    intro x y
    simp [f]
  have gdiff (n : ℕ) (x y : BoundaryCircle) :
      |g n x - g n y| ≤ (2 * scale n) * dist x y ^ α := by
    simp only [g, ← mul_sub, abs_mul, abs_of_pos (scale_pos n)]
    calc
      _ ≤ scale n * (2 * dist x y ^ α) :=
        mul_le_mul_of_nonneg_left (circle_diff α hα.le hα'.le x y) (scale_pos n).le
      _ = _ := by ring
  have hg (n : ℕ) : HolderData α (g n) :=
    ⟨2 * scale n, mul_nonneg (by norm_num) (scale_pos n).le, gdiff n⟩
  have small (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, scale n < ε / 2 :=
    scale_limit.eventually (gt_mem_nhds (half_pos hε))
  have hfn : HolderNull α f := by
    intro ε hε
    filter_upwards [small ε hε] with n hn
    constructor
    · intro x
      simp only [f, abs_of_pos (scale_pos n)]
      linarith
    · intro x y
      have hnonneg : 0 ≤ ε * dist x y ^ α :=
        mul_nonneg hε.le (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist x y) α)
      simpa [f] using hnonneg
  have hgn : HolderNull α g := by
    intro ε hε
    filter_upwards [small ε hε] with n hn
    constructor
    · intro x
      simp only [g, abs_mul, abs_of_pos (scale_pos n)]
      calc
        _ ≤ scale n * 1 := mul_le_mul_of_nonneg_left (circle_bound x) (scale_pos n).le
        _ ≤ ε := by linarith
    · intro x y
      have hn' : 2 * scale n ≤ ε := by linarith
      exact (gdiff n x y).trans
        (mul_le_mul_of_nonneg_right hn' (Real.rpow_nonneg dist_nonneg _))
  let e : BoundaryCircle := ⟨(1, 0), by norm_num⟩
  have hfval (n : ℕ) : N (f n) = empty := by
    let u : ℝ × ℝ → ℝ := fun _ => scale n
    have hu : Harmonic u := by
      refine ⟨contDiff_const.contDiffOn, ?_⟩
      intro p hp
      simp [u]
    have hn : Nodes u = ∅ := by
      ext p
      simp [Nodes, u, (scale_pos n).ne']
    exact (agree u continuous_const hu (f n) (hf n)
      ⟨e, (scale_pos n).ne'⟩ (fun _ => rfl)).1 hn
  have hgval (n : ℕ) : N (g n) = diameter := by
    let u : ℝ × ℝ → ℝ := fun p => scale n * p.1
    have hu : Harmonic u := by
      refine ⟨(contDiff_const.mul contDiff_fst).contDiffOn, ?_⟩
      intro p hp
      simp [u]
    have hn : Nodes u = Diameter := by
      ext p
      simp [Nodes, Diameter, u, (scale_pos n).ne']
    exact (agree u (continuous_const.mul continuous_fst) hu (g n) (hg n)
      ⟨e, by simpa [g, e] using (scale_pos n).ne'⟩ (fun _ => rfl)).2 hn
  have he : Tendsto (fun n => N (f n)) atTop (𝓝 empty) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hfval n).symm))
  have hd : Tendsto (fun n => N (g n)) atTop (𝓝 diameter) :=
    tendsto_const_nhds.congr' (Eventually.of_forall (fun n => (hgval n).symm))
  exact hne ((tendsto_nhds_unique he (hc f hf hfn)).trans (tendsto_nhds_unique (hc g hg hgn) hd))
