import OMAStatements.S_mo_394331

namespace Mo394331Proof

open MeasureTheory Filter Set TopologicalSpace

private noncomputable def e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ => r)
  left_inv x := by
    ext i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change |x 0| = ‖x‖
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private noncomputable def pot1D (x : ℝ) : ℝ :=
  1 / x + 1 / (1 - x) - 1 / (2 - x)

private def omega0 : Set ℝ := Set.Ioo 0 1 ∪ Set.Ioi 2

private lemma omega0_compl_eq :
    omega0ᶜ = Set.Iic 0 ∪ Set.Icc 1 2 := by
  ext z
  simp only [omega0, Set.mem_compl_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioi,
    Set.mem_Iic, Set.mem_Icc, not_or, not_and, not_lt]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases h0 : z ≤ 0
    · exact Or.inl h0
    · exact Or.inr ⟨h1 (lt_of_not_ge h0), h2⟩
  · rintro (h0 | ⟨h1, h2⟩)
    · exact ⟨fun h => by linarith, by linarith⟩
    · exact ⟨fun _ => h1, h2⟩

private lemma pot1D_integral (x : ℝ) (hx0 : 0 < x) (hx1 : x < 1) :
    IntegrableOn (fun t : ℝ => |x - t| ^ (-2 : ℝ)) omega0ᶜ ∧
    (∫ t in omega0ᶜ, |x - t| ^ (-2 : ℝ)) = pot1D x := by
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Icc 1 2) := by
    rw [Set.disjoint_left]
    intro z h1 h2
    linarith [h1.out, h2.1]
  have hneg_mp : MeasurePreserving (fun t : ℝ => -t) volume volume :=
    Measure.measurePreserving_neg volume
  let g1 : ℝ → ℝ := fun t => -(x + t)⁻¹
  have hg1_deriv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g1 ((x + t) ^ (-2 : ℝ)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht
    have hpos : x + t ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s => x + s) 1 t := (hasDerivAt_id t).const_add x
    have hd2 : HasDerivAt (fun s => (x + s)⁻¹) (-(1 : ℝ) / (x + t) ^ 2) t := hd1.inv hpos
    have hd3 := (hasDerivAt_neg ((x + t)⁻¹)).comp t hd2
    have heq : -1 * (-(1 : ℝ) / (x + t) ^ 2) = (x + t) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      ring
    exact heq ▸ hd3
  have hg1_nonneg : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ (x + t) ^ (-2 : ℝ) := by
    intro t ht
    exact Real.rpow_nonneg (by linarith [ht.out]) _
  have hg1_lim : Tendsto g1 atTop (nhds 0) := by
    have htop : Tendsto (fun t : ℝ => x + t) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    simpa [g1] using (tendsto_inv_atTop_zero.comp htop).neg
  have hint_Ioi : IntegrableOn (fun t : ℝ => (x + t) ^ (-2 : ℝ)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg' hg1_deriv hg1_nonneg hg1_lim
  have heval_Ioi : (∫ t in Set.Ioi (0 : ℝ), (x + t) ^ (-2 : ℝ)) = 1 / x := by
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hg1_deriv hg1_nonneg hg1_lim]
    simp only [g1, add_zero, sub_neg_eq_add, zero_add, one_div]
  have hint_Ici_plus : IntegrableOn (fun t : ℝ => |x - (-t)| ^ (-2 : ℝ)) (Set.Ici 0) := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hint_Ioi.congr_fun (fun t ht => ?_) measurableSet_Ioi
    have hp : 0 < x + t := by linarith [ht.out]
    simp [sub_neg_eq_add, abs_of_pos hp]
  have heval_Ici_plus : (∫ t in Set.Ici (0 : ℝ), |x - (-t)| ^ (-2 : ℝ)) = 1 / x := by
    rw [integral_Ici_eq_integral_Ioi]
    calc (∫ t in Set.Ioi (0 : ℝ), |x - (-t)| ^ (-2 : ℝ))
        = ∫ t in Set.Ioi (0 : ℝ), (x + t) ^ (-2 : ℝ) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have hp : 0 < x + t := by linarith [ht.out]
          simp [sub_neg_eq_add, abs_of_pos hp]
      _ = 1 / x := heval_Ioi
  have hpre_Iic : (fun t : ℝ => -t) ⁻¹' Set.Iic 0 = Set.Ici 0 := by
    ext t
    simp
  have hint_Iic : IntegrableOn (fun z : ℝ => |x - z| ^ (-2 : ℝ)) (Set.Iic 0) := by
    have hcomp := (hneg_mp.integrableOn_comp_preimage (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun z : ℝ => |x - z| ^ (-2 : ℝ)) (s := Set.Iic 0)).mp
    rw [hpre_Iic] at hcomp
    exact hcomp hint_Ici_plus
  have heval_Iic : (∫ z in Set.Iic (0 : ℝ), |x - z| ^ (-2 : ℝ)) = 1 / x := by
    have hset := hneg_mp.setIntegral_preimage_emb (Homeomorph.neg ℝ).measurableEmbedding
      (fun z : ℝ => |x - z| ^ (-2 : ℝ)) (Set.Iic 0)
    rw [hpre_Iic] at hset
    exact hset.symm.trans heval_Ici_plus
  let g2 : ℝ → ℝ := fun z => -(z - x)⁻¹
  have hg2_deriv : ∀ z ∈ Set.Icc (1 : ℝ) 2, HasDerivAt g2 ((z - x) ^ (-2 : ℝ)) z := by
    intro z hz
    have hpos : z - x ≠ 0 := by linarith [hz.1]
    have hd1 : HasDerivAt (fun s => s - x) 1 z := (hasDerivAt_id z).sub_const x
    have hd2 : HasDerivAt (fun s => (s - x)⁻¹) (-(1 : ℝ) / (z - x) ^ 2) z := hd1.inv hpos
    have hd3 := (hasDerivAt_neg ((z - x)⁻¹)).comp z hd2
    have heq : -1 * (-(1 : ℝ) / (z - x) ^ 2) = (z - x) ^ (-2 : ℝ) := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg,
        show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      ring
    exact heq ▸ hd3
  have hcont2 : ContinuousOn (fun z : ℝ => (z - x) ^ (-2 : ℝ)) (Set.Icc 1 2) := by
    refine ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) ?_
    intro z hz
    left
    linarith [hz.1]
  have hii2 : IntervalIntegrable (fun z : ℝ => (z - x) ^ (-2 : ℝ)) volume 1 2 :=
    hcont2.intervalIntegrable_of_Icc (by norm_num)
  have hint_Icc2 : IntegrableOn (fun z : ℝ => |x - z| ^ (-2 : ℝ)) (Set.Icc 1 2) := by
    have hioc : IntegrableOn (fun z : ℝ => (z - x) ^ (-2 : ℝ)) (Set.Ioc 1 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp hii2
    rw [← integrableOn_Icc_iff_integrableOn_Ioc] at hioc
    refine hioc.congr_fun (fun z hz => ?_) measurableSet_Icc
    have hp : 0 < z - x := by linarith [hz.1]
    rw [abs_sub_comm, abs_of_pos hp]
  have heval_Icc2 : (∫ z in Set.Icc (1 : ℝ) 2, |x - z| ^ (-2 : ℝ)) = 1 / (1 - x) - 1 / (2 - x) := by
    have heq_int : ∫ z in Set.Icc (1 : ℝ) 2, |x - z| ^ (-2 : ℝ) =
        ∫ z in (1 : ℝ)..2, (z - x) ^ (-2 : ℝ) := by
      rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by norm_num : (1 : ℝ) ≤ 2)]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      have hp : 0 < z - x := by linarith [hz.1]
      rw [abs_sub_comm, abs_of_pos hp]
    rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => hg2_deriv z (by simpa [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 2)] using hz)) hii2]
    simp [g2]
    ring
  rw [omega0_compl_eq]
  refine ⟨hint_Iic.union hint_Icc2, ?_⟩
  rw [setIntegral_union hdisj measurableSet_Icc hint_Iic hint_Icc2, heval_Iic, heval_Icc2]
  simp only [pot1D]
  ring

theorem disproof : ¬ (∀ (N : ℕ) [NeZero N] (α : ℝ) (_ : 0 < α)
    (Ω U : Set (EuclideanSpace ℝ (Fin N))) (c : ℝ),
    IsOpen Ω → IsOpen U → U.Nonempty → U ⊆ Ω →
    (∀ x ∈ frontier U, IntegrableOn (fun z => ‖x - z‖ ^ (-(N : ℝ) - α)) Ωᶜ) →
    (∀ x ∈ frontier U, (∫ z in Ωᶜ, ‖x - z‖ ^ (-(N : ℝ) - α)) = c) →
    ∃ d : ℝ, ∀ x ∈ frontier U, Metric.infDist x (frontier Ω) = d) := by
  intro hmain
  have hcont : ContinuousOn pot1D (Set.Icc (3 / 4 : ℝ) (7 / 8)) := by
    refine ((ContinuousOn.div continuousOn_const continuousOn_id fun x hx h => ?_).add
      (ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) fun x hx h => ?_)).sub
      (ContinuousOn.div continuousOn_const (continuousOn_const.sub continuousOn_id) fun x hx h => ?_)
    · simp only [id_eq] at h; linarith [hx.1, hx.2]
    · change 1 - x = 0 at h; linarith [hx.1, hx.2]
    · change 2 - x = 0 at h; linarith [hx.1, hx.2]
  have hv34 : pot1D (3 / 4) ≤ 100 / 21 := by norm_num [pot1D]
  have hv78 : (100 : ℝ) / 21 ≤ pot1D (7 / 8) := by norm_num [pot1D]
  obtain ⟨x2, hx2_mem, hx2_eq⟩ :=
    intermediate_value_Icc (by norm_num : (3 / 4 : ℝ) ≤ 7 / 8) hcont ⟨hv34, hv78⟩
  have hx2_gt : 3 / 4 < x2 := by
    rcases lt_or_eq_of_le hx2_mem.1 with hlt | heq
    · exact hlt
    · exfalso
      rw [← heq] at hx2_eq
      norm_num [pot1D] at hx2_eq
  have hx2_lt1 : x2 < 1 := by linarith [hx2_mem.2]
  have hx1_lt_x2 : (1 / 4 : ℝ) < x2 := by linarith
  let Ω : Set (EuclideanSpace ℝ (Fin 1)) := e1 ⁻¹' omega0
  let U0 : Set ℝ := Set.Ioo (1 / 4) x2
  let U : Set (EuclideanSpace ℝ (Fin 1)) := e1 ⁻¹' U0
  have hΩ_open : IsOpen Ω := (isOpen_Ioo.union isOpen_Ioi).preimage e1.continuous
  have hU_open : IsOpen U := isOpen_Ioo.preimage e1.continuous
  have hU_ne : U.Nonempty := ⟨e1.symm ((1 / 4 + x2) / 2), by simp [U, U0]; constructor <;> linarith⟩
  have hU_sub : U ⊆ Ω := fun z hz => Or.inl ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hfrontU : frontier U = e1 ⁻¹' {1 / 4, x2} := by
    change frontier (⇑e1.toHomeomorph ⁻¹' U0) = ⇑e1.toHomeomorph ⁻¹' {1 / 4, x2}
    rw [← e1.toHomeomorph.preimage_frontier U0, frontier_Ioo hx1_lt_x2]
  have he1_mp : MeasurePreserving e1 volume volume := LinearIsometryEquiv.measurePreserving e1
  have he1_emb : MeasurableEmbedding e1 := e1.toHomeomorph.measurableEmbedding
  have hnorm : ∀ x z : EuclideanSpace ℝ (Fin 1), ‖x - z‖ = |e1 x - e1 z| := by
    intro x z
    rw [← e1.norm_map (x - z), map_sub, Real.norm_eq_abs]
  have hpow : (-(1 : ℕ) : ℝ) - 1 = (-2 : ℝ) := by norm_num
  have hInt : ∀ x ∈ frontier U, IntegrableOn (fun z => ‖x - z‖ ^ (-(1 : ℕ) - (1 : ℝ))) Ωᶜ := by
    intro x hx
    rw [hfrontU] at hx
    have hx_bounds : 0 < e1 x ∧ e1 x < 1 := by
      rcases hx with h14 | hx2'
      · rw [show e1 x = 1 / 4 from h14]; norm_num
      · rw [show e1 x = x2 from hx2']; exact ⟨by linarith, hx2_lt1⟩
    have hint1D := (pot1D_integral (e1 x) hx_bounds.1 hx_bounds.2).1
    have hcomp := (he1_mp.integrableOn_comp_preimage he1_emb
      (f := fun t => |e1 x - t| ^ (-2 : ℝ)) (s := omega0ᶜ)).mpr hint1D
    refine hcomp.congr_fun (fun z _ => ?_) hΩ_open.measurableSet.compl
    rw [Function.comp_apply, hnorm, hpow]
  have hConst : ∀ x ∈ frontier U, (∫ z in Ωᶜ, ‖x - z‖ ^ (-(1 : ℕ) - (1 : ℝ))) = 100 / 21 := by
    intro x hx
    rw [hfrontU] at hx
    have hpot_x : pot1D (e1 x) = 100 / 21 := by
      rcases hx with h14 | hx2'
      · rw [show e1 x = 1 / 4 from h14]; norm_num [pot1D]
      · rw [show e1 x = x2 from hx2', hx2_eq]
    have hx_bounds : 0 < e1 x ∧ e1 x < 1 := by
      rcases hx with h14 | hx2'
      · rw [show e1 x = 1 / 4 from h14]; norm_num
      · rw [show e1 x = x2 from hx2']; exact ⟨by linarith, hx2_lt1⟩
    have heval1D := (pot1D_integral (e1 x) hx_bounds.1 hx_bounds.2).2
    calc (∫ z in Ωᶜ, ‖x - z‖ ^ (-(1 : ℕ) - (1 : ℝ)))
        = ∫ z in e1 ⁻¹' omega0ᶜ, |e1 x - e1 z| ^ (-2 : ℝ) := by
          refine setIntegral_congr_fun hΩ_open.measurableSet.compl fun z _ => ?_
          rw [hnorm, hpow]
      _ = ∫ t in omega0ᶜ, |e1 x - t| ^ (-2 : ℝ) :=
          he1_mp.setIntegral_preimage_emb he1_emb (fun t => |e1 x - t| ^ (-2 : ℝ)) omega0ᶜ
      _ = pot1D (e1 x) := heval1D
      _ = 100 / 21 := hpot_x
  obtain ⟨d, hd⟩ := hmain 1 1 (by norm_num) Ω U (100 / 21) hΩ_open hU_open hU_ne hU_sub hInt hConst
  have hx1_mem : e1.symm (1 / 4) ∈ frontier U := by
    rw [hfrontU]
    simp
  have hx2_mem' : e1.symm x2 ∈ frontier U := by
    rw [hfrontU]
    simp
  have h1_front : e1.symm 1 ∈ frontier Ω := by
    change e1.symm 1 ∈ frontier (⇑e1.toHomeomorph ⁻¹' omega0)
    rw [← e1.toHomeomorph.preimage_frontier omega0]
    simp only [Set.mem_preimage, LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.apply_symm_apply]
    have hcl : (1 : ℝ) ∈ closure omega0 := by
      have h1_mem : (1 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
        rw [closure_Ioo (by norm_num)]
        norm_num
      exact closure_mono Set.subset_union_left h1_mem
    have hnot : (1 : ℝ) ∉ interior omega0 := by
      change (1 : ℝ) ∉ interior (Set.Ioo 0 1 ∪ Set.Ioi 2)
      rw [(isOpen_Ioo.union isOpen_Ioi).interior_eq]
      simp
    exact ⟨hcl, hnot⟩
  have hfrontΩ_ne : (frontier Ω).Nonempty := ⟨e1.symm 1, h1_front⟩
  have hdist_ge : (1 / 4 : ℝ) ≤ Metric.infDist (e1.symm (1 / 4)) (frontier Ω) := by
    refine (Metric.le_infDist hfrontΩ_ne).mpr fun w hw => ?_
    have hw_not_in : e1 w ∉ omega0 := by
      have hnot_int : w ∉ interior Ω := hw.2
      rwa [hΩ_open.interior_eq] at hnot_int
    have hw_bounds : e1 w ≤ 0 ∨ 1 ≤ e1 w := by
      have : ¬ (0 < e1 w ∧ e1 w < 1) := fun h => hw_not_in (Or.inl h)
      rcases le_or_gt (e1 w) 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (not_lt.mp fun h1 => this ⟨h0, h1⟩)
    rw [dist_eq_norm, hnorm, e1.apply_symm_apply]
    rcases hw_bounds with h0 | h1
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  have hdist_lt : Metric.infDist (e1.symm x2) (frontier Ω) < 1 / 4 := by
    have hle := Metric.infDist_le_dist_of_mem h1_front (x := e1.symm x2)
    have hdx : dist (e1.symm x2) (e1.symm 1) = 1 - x2 := by
      rw [dist_eq_norm, hnorm, e1.apply_symm_apply, e1.apply_symm_apply, abs_of_nonpos (by linarith)]
      ring
    linarith [hx2_gt]
  rw [hd (e1.symm (1 / 4)) hx1_mem] at hdist_ge
  rw [hd (e1.symm x2) hx2_mem'] at hdist_lt
  linarith

end Mo394331Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394331.main) :=
  Mo394331Proof.disproof
