import OMAStatements.S_mo_401110
import Mathlib
open Set MeasureTheory
open OMA.S_mo_401110

private theorem orbit_cont (n : ℕ) : Continuous (fun c => orbit c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.pow 2).add continuous_id

private theorem mand_eq : mandelbrot = ⋂ n : ℕ, {c | ‖orbit c n‖ ≤ 2} := by
  ext c
  simp only [mandelbrot, mem_ofPred_eq, mem_iInter]
  constructor
  · intro h n
    by_contra! hn
    have hb : ∃ R : ℝ, ∀ k, ‖orbit c k‖ ≤ R := by
      rcases (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp h with ⟨R,hR⟩
      exact ⟨R, fun k => by simpa [Metric.mem_closedBall, dist_zero_right] using hR (mem_range_self k)⟩
    rcases hb with ⟨R,hR⟩
    let m := if ‖c‖ ≤ 2 then n else 1
    have hm : 2 < ‖orbit c m‖ ∧ ‖c‖ ≤ ‖orbit c m‖ := by
      by_cases hc : ‖c‖ ≤ 2
      · simpa [m,hc] using And.intro hn (hc.trans hn.le)
      · simpa [m,hc,orbit] using lt_of_not_ge hc
    let δ := ‖orbit c m‖ - 2
    have hd : 0 < δ := sub_pos.mpr hm.1
    have grow (k : ℕ) : ‖orbit c m‖ + k * δ ≤ ‖orbit c (m+k)‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hd.le
        have ha : ‖orbit c m‖ ≤ ‖orbit c (m+k)‖ := by linarith
        have ht : ‖orbit c (m+k)‖ ≥ 2 := hm.1.le.trans ha
        have hh := norm_sub_norm_le (orbit c (m+k) ^ 2) (-c)
        rw [norm_neg, sub_neg_eq_add, norm_pow] at hh
        rw [Nat.cast_succ]
        change _ ≤ ‖orbit c (m+k) ^ 2 + c‖
        have hp := mul_nonneg (show 0 ≤ ‖orbit c (m+k)‖ - 2 by linarith)
          (show 0 ≤ ‖orbit c (m+k)‖ - 1 by linarith)
        have hc := hm.2.trans ha
        dsimp [δ] at ih ⊢
        nlinarith
    obtain ⟨k,hk⟩ := exists_nat_gt ((R - ‖orbit c m‖) / δ)
    have hlt := (div_lt_iff₀ hd).mp hk
    linarith [grow k, hR (m+k)]
  · intro h
    apply (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset
    rintro _ ⟨n,rfl⟩
    simpa [Metric.mem_closedBall, dist_zero_right] using h n

private theorem mand_closed : IsClosed mandelbrot := by
  rw [mand_eq]
  exact isClosed_iInter fun n => isClosed_le (orbit_cont n).norm continuous_const

private theorem mand_bound {c : ℂ} (hc : c ∈ mandelbrot) : ‖c‖ ≤ 2 := by
  rw [mand_eq] at hc
  simpa [orbit] using (mem_iInter.mp hc 1 : ‖orbit c 1‖ ≤ 2)

private theorem mand_disk {c : ℂ} (hc : ‖c‖ ≤ 1/4) : c ∈ mandelbrot := by
  rw [mand_eq]
  have h (n : ℕ) : ‖orbit c n‖ ≤ 1/2 := by
    induction n with
    | zero => norm_num [orbit]
    | succ n ih =>
      change ‖orbit c n ^ 2 + c‖ ≤ _
      refine (norm_add_le _ _).trans ?_
      rw [norm_pow]
      nlinarith [mul_nonneg (norm_nonneg (orbit c n)) (sub_nonneg.mpr ih)]
  exact mem_iInter.mpr fun n => (h n).trans (by norm_num)

private def body (u : ℂ) : Set (ℝ × ℝ) := {p | point u p.1 p.2 ∈ mandelbrot}

private theorem point_cont (u : ℂ) : Continuous (fun p : ℝ × ℝ => point u p.1 p.2) := by
  unfold point
  fun_prop

private theorem coords_bound {u : ℂ} (hu : ‖u‖ = 1) {x y : ℝ} (h : point u x y ∈ mandelbrot) : |x| ≤ 2 ∧ |y| ≤ 2 := by
  have hb := mand_bound h
  rw [point, norm_mul, hu, one_mul] at hb
  constructor
  · exact (by simpa using Complex.abs_re_le_norm ((x : ℂ) + (y : ℂ) * Complex.I) : |x| ≤ _).trans hb
  · exact (by simpa using Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * Complex.I) : |y| ≤ _).trans hb

private theorem body_compact {u : ℂ} (hu : ‖u‖ = 1) : IsCompact (body u) := by
  refine ((isCompact_Icc (a := (-2 : ℝ)) (b := 2)).prod (isCompact_Icc (a := (-2 : ℝ)) (b := 2))).of_isClosed_subset (mand_closed.preimage (point_cont u)) ?_
  intro p hp
  exact ⟨abs_le.mp (coords_bound hu hp).1, abs_le.mp (coords_bound hu hp).2⟩

private theorem point_small {u : ℂ} (hu : ‖u‖ = 1) {x y : ℝ} (hx : |x| ≤ 1/8) (hy : |y| ≤ 1/8) : point u x y ∈ mandelbrot := by
  apply mand_disk
  rw [point,norm_mul,hu,one_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

private theorem shadow_eq (u : ℂ) : shadow u = Prod.snd '' body u := by
  ext y
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨(x,y),hx,rfl⟩
  · rintro ⟨⟨x,t⟩,ht,rfl⟩
    exact ⟨x,ht⟩

private noncomputable def topX (u : ℂ) (y : ℝ) : ℝ := sSup {x | point u x y ∈ mandelbrot}

private theorem top_spec {u : ℂ} (hu : ‖u‖ = 1) {y : ℝ} (hy : y ∈ shadow u) :
    point u (topX u y) y ∈ mandelbrot ∧ ∀ x, point u x y ∈ mandelbrot → x ≤ topX u y := by
  let S : Set ℝ := {x | point u x y ∈ mandelbrot}
  have hc : Continuous (fun x : ℝ => point u x y) := (point_cont u).comp (continuous_id.prodMk continuous_const)
  have hs : IsCompact S := by
    refine (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).of_isClosed_subset (mand_closed.preimage hc) ?_
    exact fun x hx => abs_le.mp (coords_bound hu hx).1
  obtain ⟨x,hx,hm⟩ := hs.exists_isMaxOn hy continuous_id.continuousOn
  have he : sSup S = x := csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨x,hx⟩ (fun t ht => hm ht) (fun t ht => ⟨x,hx,ht⟩)
  rw [show topX u y = x from he]
  exact ⟨hx,fun t ht => hm ht⟩

private theorem top_meas {u : ℂ} (hu : ‖u‖ = 1) : Measurable (topX u) := by
  apply measurable_of_Ici
  intro a
  let S := Prod.snd '' (body u ∩ {p : ℝ × ℝ | a ≤ p.1})
  have hs : IsClosed S := ((body_compact hu).inter_right (isClosed_le continuous_const continuous_fst) |>.image continuous_snd).isClosed
  have hc : IsClosed (shadow u) := by rw [shadow_eq]; exact ((body_compact hu).image continuous_snd).isClosed
  have hzero (y : ℝ) (hy : y ∉ shadow u) : topX u y = 0 := by
    unfold topX
    rw [show {x | point u x y ∈ mandelbrot} = ∅ from eq_empty_iff_forall_notMem.mpr (fun x hx => hy ⟨x,hx⟩), Real.sSup_empty]
  have he : topX u ⁻¹' Ici a = S ∪ (if a ≤ 0 then (shadow u)ᶜ else ∅) := by
    ext y
    change a ≤ topX u y ↔ y ∈ S ∪ _
    by_cases hy : y ∈ shadow u
    · have hS : y ∈ S ↔ a ≤ topX u y := by
        constructor
        · rintro ⟨⟨x,t⟩,⟨hx,ha⟩,rfl⟩
          exact ha.trans ((top_spec hu hy).2 x hx)
        · exact fun h => ⟨(topX u y,y),⟨(top_spec hu hy).1,h⟩,rfl⟩
      by_cases ha : a ≤ 0 <;> simp [ha,hy,hS]
    · have hS : y ∉ S := by rintro ⟨⟨x,t⟩,⟨hx,_⟩,rfl⟩; exact hy ⟨x,hx⟩
      by_cases ha : a ≤ 0 <;> simp [ha,hy,hS,hzero y hy]
  rw [he]
  exact hs.measurableSet.union (by split_ifs <;> simp [hc.measurableSet.compl])

private theorem coords_unique {u : ℂ} (hu : ‖u‖ = 1) {x y t s : ℝ} (h : point u x y = point u t s) : x = t ∧ y = s := by
  have hn : u ≠ 0 := by intro h; simp [h] at hu
  have he := mul_left_cancel₀ hn h
  exact ⟨by simpa using congrArg Complex.re he, by simpa using congrArg Complex.im he⟩

private theorem vis_meas {u : ℂ} (hu : ‖u‖ = 1) : MeasurableSet (visible u) := by
  let g : ℂ → ℂ := fun z => z / u
  have hg : Continuous g := continuous_id.div_const _
  have he (z : ℂ) : point u (g z).re (g z).im = z := by
    have hn : u ≠ 0 := by intro h; simp [h] at hu
    unfold point
    rw [Complex.re_add_im]
    change u * (z / u) = z
    field_simp
  have hset : visible u = mandelbrot ∩ {z | (g z).re = topX u (g z).im} := by
    ext z
    constructor
    · rintro ⟨x,y,rfl,hz,hm⟩
      obtain ⟨hx,hy⟩ := coords_unique hu (he (point u x y))
      refine ⟨hz, ?_⟩
      change (g _).re = topX u (g _).im
      rw [hx,hy]
      have h := top_spec hu (show y ∈ shadow u from ⟨x,hz⟩)
      exact le_antisymm (h.2 x hz) (le_of_not_gt fun ht => hm _ ht h.1)
    · rintro ⟨hz,hx⟩
      refine ⟨(g z).re,(g z).im,(he z).symm,hz,?_⟩
      have hh : point u (g z).re (g z).im ∈ mandelbrot := by rwa [he z]
      have h := top_spec hu (show (g z).im ∈ shadow u from ⟨_,hh⟩)
      exact fun t ht hm => (not_le_of_gt ht) ((h.2 t hm).trans_eq hx.symm)
  rw [hset]
  exact mand_closed.measurableSet.inter (measurableSet_eq_fun (Complex.continuous_re.comp hg).measurable ((top_meas hu).comp (Complex.continuous_im.comp hg).measurable))

private theorem vis_front {u : ℂ} : visible u ⊆ frontier mandelbrot := by
  rintro z ⟨x,y,rfl,hz,hm⟩
  refine ⟨subset_closure hz,fun hi => ?_⟩
  have hc : Continuous (fun t : ℝ => point u t y) := (point_cont u).comp (continuous_id.prodMk continuous_const)
  have hn := hc.continuousAt (x := x) (mem_interior_iff_mem_nhds.mp hi)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hn
  have hmem : x + ε/2 ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    linarith
  exact hm _ (by linarith) (hb hmem)

theorem OMA.solution : type_of% @OMA.S_mo_401110.main := by
  intro u hu
  classical
  have hv := vis_meas hu
  have hneg : ‖-u‖ = 1 := by simpa using hu
  have hsc : IsCompact (shadow u) := by rw [shadow_eq]; exact (body_compact hu).image continuous_snd
  let J : Set ℝ := Icc (-(1/8 : ℝ)) (1/8)
  have hJ : J ⊆ shadow u := fun y hy => ⟨0, point_small hu (by norm_num) (abs_le.mpr hy)⟩
  have hJpos : 0 < volume J := by simp [J, Real.volume_Icc]
  have hp : 0 < volume (shadow u) := hJpos.trans_le (measure_mono hJ)
  have hf : volume (shadow u) < ⊤ := hsc.measure_lt_top
  let f : ℝ → ℂ := fun y => point u (topX u y) y
  have hfm : Measurable f := (point_cont u).measurable.comp ((top_meas hu).prodMk measurable_id)
  have hh (y : ℝ) (hy : y ∈ shadow u) : f y ∈ visible u :=
    ⟨topX u y,y,rfl,(top_spec hu hy).1,fun t ht hm => (not_le_of_gt ht) ((top_spec hu hy).2 t hm)⟩
  refine ⟨hsc,hp,hf,hv,f,hfm,fun y hy => ⟨topX u y,rfl,hh y hy⟩,?_⟩
  dsimp only
  have eval (s : Set ℂ) (hs : MeasurableSet s) :
      ((volume (shadow u))⁻¹ • Measure.map f (volume.restrict (shadow u))) s =
        (volume (shadow u))⁻¹ * volume (f ⁻¹' s ∩ shadow u) := by
    rw [Measure.smul_apply, Measure.map_apply hfm hs, Measure.restrict_apply (hfm hs)]
    rfl
  have one (s : Set ℂ) (hs : MeasurableSet s) (h : visible u ⊆ s) :
      ((volume (shadow u))⁻¹ • Measure.map f (volume.restrict (shadow u))) s = 1 := by
    have he : f ⁻¹' s ∩ shadow u = shadow u := inter_eq_right.mpr (fun y hy => h (hh y hy))
    rw [eval s hs, he, ENNReal.inv_mul_cancel hp.ne' hf.ne]
  refine ⟨one _ isClosed_frontier.measurableSet vis_front,one _ hv subset_rfl,?_⟩
  rw [eval _ (vis_meas hneg)]
  have excl : Disjoint (f ⁻¹' visible (-u) ∩ shadow u) J := by
    refine disjoint_left.mpr ?_
    intro y hy hyJ
    obtain ⟨x,t,he,hmem,hmax⟩ := hy.1
    have reflect (a b : ℝ) : point (-u) a b = point u (-a) (-b) := by simp [point]; ring
    rw [reflect] at he
    obtain ⟨hx,hty⟩ := coords_unique hu he
    change topX u y = -x at hx
    have hb := top_spec hu hy.2
    have hl := hb.2 (1/8) (point_small hu (by norm_num) (abs_le.mpr hyJ))
    have ht : x < 1/8 := by linarith
    apply hmax (1/8) ht
    rw [reflect, ← hty]
    exact point_small hu (by norm_num) (abs_le.mpr hyJ)
  have hadd : volume (f ⁻¹' visible (-u) ∩ shadow u) + volume J ≤ volume (shadow u) := by
    rw [← measure_union excl measurableSet_Icc]
    exact measure_mono (union_subset inter_subset_right hJ)
  have hlt : volume (f ⁻¹' visible (-u) ∩ shadow u) < volume (shadow u) := by
    exact lt_of_lt_of_le (ENNReal.lt_add_right (le_trans le_self_add hadd |>.trans_lt hf).ne hJpos.ne') hadd
  calc
    _ < (volume (shadow u))⁻¹ * volume (shadow u) :=
      ENNReal.mul_lt_mul_right (ENNReal.inv_pos.mpr hf.ne).ne' (by simpa using hp.ne') hlt
    _ = 1 := ENNReal.inv_mul_cancel hp.ne' hf.ne
