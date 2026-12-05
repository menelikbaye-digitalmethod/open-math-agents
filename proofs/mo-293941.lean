import OMAStatements.S_mo_293941
import Mathlib

namespace LpArea
open OMA.S_mo_293941 Real Set MeasureTheory ProbabilityTheory Finset
theorem graph {d : ℕ} {p : ℝ} (hp : 1≤p) (x : X d) (y : ℝ) :
    (x ∈ patch p ∧ y=height p x) ↔
      (0<y ∧ (∀ i, 0<x i ∧ x i<y) ∧ y^p+∑ i,(x i)^p=1) := by
  have hn : p ≠ 0 := by linarith
  constructor
  · rintro ⟨⟨hr, hx⟩,rfl⟩
    refine ⟨rpow_pos_of_pos hr _,hx,?_⟩
    unfold height
    rw [← rpow_mul hr.le,one_div_mul_cancel hn,rpow_one]
    unfold OMA.S_mo_293941.residual; ring
  · rintro ⟨hy,hx,he⟩
    have hr : OMA.S_mo_293941.residual p x = y^p := by unfold OMA.S_mo_293941.residual; linarith
    have hh : height p x = y := by
      rw [height,hr,←rpow_mul hy.le, mul_one_div_cancel hn,rpow_one]
    exact ⟨⟨hr.symm ▸ rpow_pos_of_pos hy _,hh.symm ▸ hx⟩,hh.symm⟩

theorem derivative {d : ℕ} {p : ℝ} (hp : 1≤p) (x : X d) (hx : x∈patch p) (i : Fin d) :
    OMA.S_mo_293941.slope p x i = -((x i/height p x)^(p-1)) := by
  obtain ⟨hr,xx⟩ := hx
  have hx0 := (xx i).1
  have pp : 0<p := by linarith
  let C := ∑ j ∈ univ.erase i, (x j)^p
  have ff (t : ℝ) : OMA.S_mo_293941.residual p (Function.update x i t) = 1-(C+t^p) := by
    unfold OMA.S_mo_293941.residual
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [Function.update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have ff0 : 1-(C+(x i)^p)=OMA.S_mo_293941.residual p x := by simpa using (ff (x i)).symm
  have dd := ((hasDerivAt_const (x i) (1:ℝ)).sub
    ((hasDerivAt_const (x i) C).add (Real.hasDerivAt_rpow_const (x:=x i) (p:=p) (Or.inl hx0.ne'))))
  have dd' := dd.rpow_const (p:=1/p) (Or.inl (show 1-(C+(x i)^p)≠0 by rw [ff0]; exact hr.ne'))
  unfold OMA.S_mo_293941.slope height
  simp_rw [ff]
  simp only [Pi.sub_apply,Pi.add_apply] at dd'
  rw [dd'.deriv]
  rw [ff0,Real.div_rpow hx0.le (rpow_nonneg hr.le _), ← rpow_mul hr.le]
  have hp0 := pp.ne'
  have expid : 1/p-1= -((1/p)*(p-1)) := by field_simp; ring
  rw [expid,Real.rpow_neg hr.le]
  field_simp
  <;> ring
end LpArea

namespace LpArea
open OMA.S_mo_293941 Real Set MeasureTheory ProbabilityTheory Finset
theorem bounds {d : ℕ} {p : ℝ} (hp : 1≤p) (x : X d) :
    weight p x ∈ Icc 0 (sqrt (d+1)) := by
  unfold weight
  split_ifs with h
  · obtain ⟨hr,hx⟩ := h
    refine ⟨sqrt_nonneg _,sqrt_le_sqrt ?_⟩
    have H (i : Fin d) : ((x i/height p x)^(p-1))^2 ≤ 1 := by
      have pos : 0<height p x := rpow_pos_of_pos hr _
      have r0 := div_nonneg (hx i).1.le pos.le
      have r1 := (div_le_one pos).mpr (hx i).2.le
      have b := rpow_le_one r0 r1 (sub_nonneg.mpr hp)
      nlinarith [rpow_nonneg r0 (p-1)]
    have S := sum_le_sum (s:=univ) (fun i _ => H i)
    simp at S
    linarith
  · exact ⟨le_rfl,sqrt_nonneg _⟩

theorem patch_meas {d : ℕ} {p : ℝ} (hp : 1≤p) : MeasurableSet (patch (d:=d) p) := by
  unfold patch
  have mr : Measurable (OMA.S_mo_293941.residual (d:=d) p) := by unfold OMA.S_mo_293941.residual; fun_prop
  have mh : Measurable (height (d:=d) p) := by unfold height; fun_prop
  apply (measurableSet_lt measurable_const mr).inter
  change MeasurableSet {x : X d | ∀ i, 0<x i ∧ x i<height p x}
  rw [show {x : X d | ∀ i, 0<x i ∧ x i<height p x} = ⋂ i : Fin d, {x : X d | 0<x i} ∩ {x | x i<height p x} by ext x; simp]
  exact MeasurableSet.iInter fun i =>
    (measurableSet_lt measurable_const (measurable_pi_apply i)).inter
      (measurableSet_lt (measurable_pi_apply i) mh)

theorem weight_meas {d : ℕ} {p : ℝ} (hp : 1≤p) : Measurable (weight (d:=d) p) := by
  have mh : Measurable (height (d:=d) p) := by unfold height OMA.S_mo_293941.residual; fun_prop
  classical
  unfold weight
  exact Measurable.ite (patch_meas hp) (by fun_prop) measurable_const

theorem patch_cube {d : ℕ} {p : ℝ} (hp : 1≤p) : patch (d:=d) p ⊆ Icc 0 1 := by
  intro x h
  obtain ⟨hr,hx⟩ := h
  refine ⟨fun i => (hx i).1.le,fun i => (hx i).2.le.trans ?_⟩
  have a : OMA.S_mo_293941.residual p x ≤ 1 := by
    unfold OMA.S_mo_293941.residual
    have non := sum_nonneg (s:=univ) (fun j _ => rpow_nonneg (hx j).1.le p)
    linarith
  exact rpow_le_one hr.le a (by positivity)
end LpArea

namespace LpArea
open OMA.S_mo_293941 Real Set MeasureTheory Finset
/-- Every graph of a measurable real function of the remaining coordinates
has zero projected volume. This applies to both coordinate faces and ties. -/
theorem face_null {m : ℕ} (i : Fin (m+1)) (g : X m → ℝ) (hg : Measurable g) :
    volume {x : X (m+1) | x i=g (fun j => x (i.succAbove j))}=0 := by
  let E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i
  let S := {z : ℝ × X m | z.1=g z.2}
  have hS : MeasurableSet S := measurableSet_eq_fun measurable_fst (hg.comp measurable_snd)
  have hn : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS]
    simp [S]
  have h := (volume_preserving_piFinSuccAbove (fun _ : Fin (m+1) => ℝ) i).measure_preimage hS.nullMeasurableSet
  exact h.trans hn

theorem seam_null {d : ℕ} {p : ℝ} (hp : 1≤p) (i : Fin d) :
    volume {x : X d | x i=0 ∨ (0<x i ∧ (x i)^p=OMA.S_mo_293941.residual p x)}=0 := by
  cases d with
  | zero => exact Fin.elim0 i
  | succ m =>
    let g (x : X m) := ((1-∑ j, (x j)^p)/2)^(1/p)
    have hg : Measurable g := by unfold g; fun_prop
    apply measure_mono_null (t:={x : X (m+1) | x i=0} ∪ {x | x i=g (fun j => x (i.succAbove j))})
    · intro x h
      rcases h with h | ⟨hx,hr⟩
      · exact Or.inl h
      · right
        change x i = ((1-∑ j, (x (i.succAbove j))^p)/2)^(1/p)
        unfold OMA.S_mo_293941.residual at hr
        rw [i.sum_univ_succAbove] at hr
        have r : (1-∑ j, (x (i.succAbove j))^p)/2=(x i)^p := by linarith
        rw [r,←rpow_mul hx.le,mul_one_div_cancel (by linarith : p≠0),rpow_one]
    · exact measure_union_null (face_null i (fun _ => 0) measurable_const) (face_null i g hg)
end LpArea

namespace LpArea
open OMA.S_mo_293941 Real Set MeasureTheory ProbabilityTheory Finset
instance cubeProb (d : ℕ) : IsProbabilityMeasure (cube d) where
  measure_univ := by simp [cube,Real.volume_Icc_pi]
theorem mean_one {d : ℕ} {p : ℝ} (hp : 1≤p) :
    area d p = copies d * ∫ x, weight p x ∂cube d := by
  unfold area
  congr 1
  let f (x : X d) := sqrt (1+∑ i, ((x i/height p x)^(p-1))^2)
  change (∫ x in patch p, sqrt (1+∑ i, (OMA.S_mo_293941.slope p x i)^2)) =
    ∫ x in Icc 0 1, (patch p).indicator f x
  rw [integral_indicator (patch_meas hp),Measure.restrict_restrict (patch_meas hp),
    inter_eq_left.mpr (patch_cube hp)]
  apply setIntegral_congr_fun (patch_meas hp)
  intro x hx
  simp [f,derivative hp x hx]

theorem stats {d : ℕ} {p : ℝ} (hp : 1≤p) (N : ℕ) (hN : 0<N) :
      (∫ sample, estimate (d:=d) (N:=N) p sample ∂Measure.pi (fun _ => cube d)) = area d p ∧
      variance (estimate (N:=N) p) (Measure.pi (fun _ => cube d)) ≤
        (copies d)^2*(d+1)/(4*N) := by
  let μ : Fin N → Measure (X d) := fun _ => cube d
  have hM := (weight_meas (d:=d) hp).aestronglyMeasurable (μ:=cube d)
  have hb := Filter.Eventually.of_forall (bounds (d:=d) hp) (f:=ae (cube d))
  have hL := memLp_of_bounded hb hM 2
  have hh : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have V := variance_le_sq_of_bounded hb hM.aemeasurable
  have hi (j : Fin N) : Integrable (fun x : Fin N → X d => weight p (x j)) (Measure.pi μ) :=
    integrable_comp_eval (μ:=μ) (i:=j) (hL.integrable (by norm_num))
  constructor
  · unfold estimate
    rw [integral_const_mul, integral_finset_sum _ (fun j _ => hi j),mean_one hp]
    simp only [integral_comp_eval (μ:=μ) hM,μ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  · unfold estimate
    have eqsum (x : Fin N → X d) : (∑ j, weight p (x j)) = (∑ j : Fin N, fun v : Fin N → X d => weight p (v j)) x := by simp [Finset.sum_apply]
    simp_rw [eqsum]
    rw [variance_const_mul,variance_sum_pi (μ:=μ) (X:=fun _ => weight p) (fun _ => hL)]
    simp only [μ,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at *
    have hs : (sqrt ((d:ℝ)+1))^2=(d:ℝ)+1 := sq_sqrt (by positivity)
    simp only [sub_zero] at V
    calc
      _ ≤ (copies d / N)^2*((N:ℝ)*(sqrt (d+1)/2)^2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left V (by positivity)) (sq_nonneg _)
      _ = _ := by simp only [div_pow,hs]; field_simp; ring
end LpArea

theorem OMA.solution : type_of% @OMA.S_mo_293941.main := by
  intro d p hp
  exact ⟨LpArea.graph hp, LpArea.derivative hp, LpArea.bounds hp, LpArea.seam_null hp, LpArea.stats hp⟩
