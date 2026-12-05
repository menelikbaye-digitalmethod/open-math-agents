import OMAStatements.S_mo_133510
import Mathlib
open Topology Set
open scoped NNReal

private theorem noCharts (n : ℕ) (C : ChartedSpace (Fin n → ℝ) ℝ≥0) : False := by
  letI := C
  let e := chartAt (Fin n → ℝ) (0 : ℝ≥0)
  have hs : (0 : ℝ≥0) ∈ e.source := mem_chart_source _ _
  have ht := e.map_source hs
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_source 0 hs
  let a : ℝ≥0 := ⟨r/2, by positivity⟩
  have ha : a ∈ e.source := hball (by
    change dist (a:ℝ) 0 < r
    rw [Real.dist_eq, sub_zero]
    have haa : (0 : ℝ) ≤ (a : ℝ) := a.property
    rw [abs_of_nonneg haa]
    change r / 2 < r
    linarith)
  have hne : e a ≠ e 0 := fun h => (show a ≠ 0 from by intro h; have hh := congrArg NNReal.toReal h; change r/2 = 0 at hh; linarith) (e.injOn ha hs h)
  let v := e a - e 0
  have hv : v ≠ 0 := sub_ne_zero.mpr hne
  let f := fun t : ℝ => e 0 + t • v
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hfo : IsOpen (f ⁻¹' e.target) := e.open_target.preimage hf
  have hf0 : f 0 = e 0 := by simp [f]
  obtain ⟨d, hd, hD⟩ := Metric.isOpen_iff.mp hfo 0 (by simpa only [Set.mem_preimage,hf0] using ht)
  let I := Icc (-(d/2)) (d/2)
  have hI : MapsTo f I e.target := by
    intro t ht'; apply hD; rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; obtain ⟨h1,h2⟩ := ht'; constructor <;> linarith
  let g := fun t => (e.symm (f t) : ℝ)
  have hg : ContinuousOn g I := continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.comp hf.continuousOn hI)
  have hginj : InjOn g I := by
    intro x hx y hy h
    have he := e.symm.injOn (hI hx) (hI hy) (Subtype.ext h)
    have he' : x • v = y • v := add_left_cancel he
    have hz : (x-y) • v = 0 := by rw [sub_smul, he', sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right hv)
  have hm : StrictMonoOn g I ∨ StrictAntiOn g I := by
    rcases le_total (g (-(d/2))) (g (d/2)) with h|h
    · exact Or.inl (ContinuousOn.strictMonoOn_of_injOn_Icc (by linarith) h hg hginj)
    · exact Or.inr (ContinuousOn.strictAntiOn_of_injOn_Icc (by linarith) h hg hginj)
  have hz : g 0 = 0 := by simp [g,hf0,e.left_inv hs]
  have h0 : (0:ℝ) ∈ I := ⟨by linarith, by linarith⟩
  rcases hm with hm | hm
  · have hl : -(d/2) ∈ I := ⟨le_rfl, by linarith⟩
    have hh := hm hl h0 (by linarith); rw [hz] at hh; exact (not_lt_of_ge (e.symm (f (-(d/2)))).property) hh
  · have hr' : d/2 ∈ I := ⟨by linarith, le_rfl⟩
    have hh := hm h0 hr' (by linarith); rw [hz] at hh; exact (not_lt_of_ge (e.symm (f (d/2))).property) hh

theorem OMA.solution : type_of% @OMA.S_mo_133510.main := by
  let q : ℝ → ℝ≥0 := fun x => ⟨|x|,abs_nonneg x⟩
  refine ⟨fun g x => ((g:ℤ):ℝ)*x, q, ?_, ?_, ?_, ?_, ?_, fun n ⟨C⟩ => noCharts n C⟩
  · simp
  · intros; simp [mul_assoc]
  · intro g; fun_prop
  · apply Topology.IsQuotientMap.of_inverse (f := fun x : ℝ≥0 => (x:ℝ))
    · exact continuous_subtype_val
    · exact continuous_abs.subtype_mk _
    · intro x; exact Subtype.ext (abs_of_nonneg x.property)
  · intro x y
    change (⟨|x|,_⟩ : ℝ≥0) = ⟨|y|,_⟩ ↔ _
    rw [Subtype.ext_iff, abs_eq_abs]
    constructor
    · rintro (h|h)
      · exact ⟨1, by simpa using h⟩
      · exact ⟨-1, by simp [h]⟩
    · rintro ⟨g,h⟩
      rcases Int.units_eq_one_or g with hg|hg
      · left; simpa [hg] using h
      · right; have hh : -x = y := by simpa [hg] using h
        linarith
