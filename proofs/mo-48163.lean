import OMAStatements.S_mo_48163
import Mathlib
open MeasureTheory Set
open OMA.S_mo_48163

private theorem strip (d : ℝ) :
    (volume.restrict (Ico (0 : ℝ) 1)) {u : ℝ | u + d ∈ Ico (0 : ℝ) 1} =
      ENNReal.ofReal (max 0 (1 - |d|)) := by
  have he : {u : ℝ | u + d ∈ Ico (0 : ℝ) 1} = Ico (-d) (1-d) := by
    ext u
    simp only [mem_ofPred_eq, mem_Ico]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  rw [he, Measure.restrict_apply measurableSet_Ico, inter_comm, Ico_inter_Ico, Real.volume_Ico]
  have hm (a : ℝ) : ENNReal.ofReal (max 0 a) = ENNReal.ofReal a := by simp
  rw [hm]
  congr 1
  by_cases hd : 0 ≤ d
  · rw [abs_of_nonneg hd, max_eq_left (by linarith : -d ≤ 0), min_eq_right (by linarith : 1-d ≤ 1), sub_zero]
  · rw [abs_of_neg (lt_of_not_ge hd), max_eq_right (by linarith : 0 ≤ -d), min_eq_left (by linarith : 1 ≤ 1-d)]

theorem OMA.solution : type_of% @OMA.S_mo_48163.main := by
  intro n hn angle
  let I := Fin n × Fin 2
  let U := I → ℝ
  let X := Fin 2 → ℝ
  let μ : Measure U := Measure.pi (fun _ : I => volume.restrict (Ico (0 : ℝ) 1))
  let A : Set (U × X) := {p | ∀ i : I, p.1 i + gridCoord (angle i.1) p.2 i.2 ∈ Ico (0 : ℝ) 1}
  have hA : MeasurableSet A := by
    change MeasurableSet {p : U × X | ∀ i : I, p.1 i + gridCoord (angle i.1) p.2 i.2 ∈ Ico (0 : ℝ) 1}
    rw [show {p : U × X | ∀ i : I, p.1 i + gridCoord (angle i.1) p.2 i.2 ∈ Ico (0 : ℝ) 1} = ⋂ i : I, {p : U × X | p.1 i + gridCoord (angle i.1) p.2 i.2 ∈ Ico (0 : ℝ) 1} by ext; simp]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_Ico.preimage
    unfold gridCoord
    split <;> fun_prop
  let f : U → X → ENNReal := fun u x => A.indicator 1 (u,x)
  have hf : Measurable (Function.uncurry f) := (measurable_const.indicator hA)
  have hleft (u : U) : (∫⁻ x, f u x) = volume {x : X | ∀ i : I, u i + gridCoord (angle i.1) x i.2 ∈ Ico (0 : ℝ) 1} := by
    let g : X → U × X := fun x => (u,x)
    have hg : Measurable g := measurable_const.prodMk measurable_id
    change (∫⁻ x, f u x) = volume (g ⁻¹' A)
    rw [← lintegral_indicator_one (hA.preimage hg)]
    apply lintegral_congr
    intro x
    exact (Set.indicator_comp_right g (g := (1 : U × X → ENNReal)) (x := x)).symm
  have hright (x : X) : (∫⁻ u, f u x ∂μ) = ∏ i : I, ENNReal.ofReal (max 0 (1 - |gridCoord (angle i.1) x i.2|)) := by
    let g : U → U × X := fun u => (u,x)
    have hg : Measurable g := measurable_id.prodMk measurable_const
    calc
      (∫⁻ u, f u x ∂μ) = μ (g ⁻¹' A) := by
        rw [← lintegral_indicator_one (hA.preimage hg)]
        apply lintegral_congr
        intro u
        exact (Set.indicator_comp_right g (g := (1 : U × X → ENNReal)) (x := u)).symm
      _ = ∏ i : I, (volume.restrict (Ico (0 : ℝ) 1)) {t : ℝ | t + gridCoord (angle i.1) x i.2 ∈ Ico (0 : ℝ) 1} := by
        rw [show g ⁻¹' A = univ.pi (fun i : I => {t : ℝ | t + gridCoord (angle i.1) x i.2 ∈ Ico (0 : ℝ) 1}) by
          ext u
          exact (Set.mem_univ_pi (f := u) (t := fun i : I => {t : ℝ | t + gridCoord (angle i.1) x i.2 ∈ Ico (0 : ℝ) 1})).symm]
        exact Measure.pi_pi _ _
      _ = _ := by simp only [strip]
  calc
    _ = ∫⁻ u : U, (∫⁻ x : X, f u x) ∂μ := lintegral_congr (fun u => (hleft u).symm)
    _ = ∫⁻ x : X, ∫⁻ u : U, f u x ∂μ := lintegral_lintegral_swap hf.aemeasurable
    _ = _ := lintegral_congr hright
