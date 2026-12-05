import OMAStatements.S_mo_397714

-- Problem: mo-397714 (statement written in this run, statements/mo-397714.lean)
-- Credit: @julianibarz

open Set Manifold
open scoped ContDiff
open OMA.S_mo_397714

namespace MO397714

abbrev Point := Fin 0 → ℝ

theorem chart_second_const (x : Point) (c : ℝ) :
    iteratedFDeriv ℝ 2 (inChart (E := Point) x (fun _ => c)) = 0 :=
  iteratedFDeriv_const_of_ne (by norm_num) c

theorem regular_const (α c : ℝ) :
    Regular (E := Point) (Set.univ : Set Point) α (fun _ => c) := by
  intro x _
  refine ⟨(chartAt Point x).target, (chartAt Point x).open_target, mem_chart_target Point x,
    Subset.rfl, contDiff_const.contDiffOn, 0, le_rfl, ?_⟩
  intro y _ z _
  simp [chart_second_const]

theorem solves_const (α c : ℝ) :
    Solves (Pi.basisFun ℝ (Fin 0))
      (0 : Point → Point →L[ℝ] Point →L[ℝ] ℝ)
      (fun _ => -1) (fun _ => 0) 0 α (fun _ => 0) (fun _ => c) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    exact regular_const α c x (mem_univ x)
  · intro x _
    simp [laplace]
  · intro x hx
    norm_num at hx

end MO397714

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_397714.main) := by
  intro h
  let P : Fin 1 → MO397714.Point × Set MO397714.Point := fun _ => (0, univ)
  have hcover : Cover (E := MO397714.Point) {x : MO397714.Point | (-1 : ℝ) ≤ 0} P := by
    constructor
    · intro i
      change IsCompact (univ : Set MO397714.Point) ∧ univ ⊆ (chartAt MO397714.Point 0).source
      exact ⟨Set.finite_univ.isCompact, by rw [chartAt_self_eq]; exact Subset.rfl⟩
    · intro x hx
      exact ⟨0, by simp [P]⟩
  have hg : SmoothMetric (Pi.basisFun ℝ (Fin 0))
      (0 : MO397714.Point → MO397714.Point →L[ℝ] MO397714.Point →L[ℝ] ℝ) := by
    refine ⟨fun x v w => rfl, ?_, fun x i => Fin.elim0 i⟩
    intro x v hv
    exact (hv (Subsingleton.elim _ _)).elim
  obtain ⟨ε, hε, huniq⟩ := h MO397714.Point MO397714.Point (Fin 0)
    (Pi.basisFun ℝ (Fin 0)) 0 (fun _ => -1) (fun _ => 0)
    hg contMDiff_const (by intro x hx; norm_num at hx)
    (by simp)
    contMDiff_const 1 P hcover 0 (1 / 2) (by norm_num) (by norm_num)
  obtain ⟨u, _, hu⟩ := huniq (fun _ => 0) (by
    intro x _
    exact MO397714.regular_const (1 / 2) 0 x (mem_univ x)) (by
    intro i
    constructor
    · intro z _
      rw [MO397714.chart_second_const]
      simp [inChart, hε.le]
    · intro y _ z _
      simpa [MO397714.chart_second_const] using
        mul_nonneg hε.le (Real.rpow_nonneg (dist_nonneg : 0 ≤ dist y z) (1 / 2)))
  have hpoint : (0 : MO397714.Point) ∈ {x : MO397714.Point | (-1 : ℝ) ≤ 0} := by
    norm_num
  have hzero : u 0 = 0 := hu _ (MO397714.solves_const (1 / 2) 0) hpoint
  have hone : u 0 = 1 := hu _ (MO397714.solves_const (1 / 2) 1) hpoint
  linarith
