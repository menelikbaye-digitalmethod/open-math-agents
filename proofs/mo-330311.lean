import OMAStatements.S_mo_330311

noncomputable section

namespace OMA.Mo330311

open OMA.S_mo_330311

abbrev L2 := lp (fun _ : ℕ => ℝ) 2

private def coord0 : L2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x => x 0
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun x => by
      rw [one_mul]
      exact lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) x 0)

private lemma isHyperplane_coord0 (c : ℝ) : IsHyperplane {x : L2 | x 0 = c} := by
  let x₀ : L2 := lp.single 2 0 c
  let A : AffineSubspace ℝ L2 := AffineSubspace.mk' x₀ (LinearMap.ker coord0.toLinearMap)
  have hx0 : x₀ 0 = c := by simp [x₀, lp.single_apply]
  have hA : (A : Set L2) = {x : L2 | x 0 = c} := by
    ext x
    simp only [A, SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, vsub_eq_sub, Set.mem_ofPred_eq]
    change (x - x₀) 0 = 0 ↔ x 0 = c
    rw [lp.coeFn_sub, Pi.sub_apply, hx0, sub_eq_zero]
  refine ⟨A, hA, ⟨x₀, hx0⟩, ?_, ?_⟩
  · have hpre : {x : L2 | x 0 = c} = coord0 ⁻¹' {c} := rfl
    rw [hpre]
    exact isClosed_singleton.preimage coord0.continuous
  · rw [AffineSubspace.direction_mk']
    have hsurj : Function.Surjective coord0.toLinearMap := fun r =>
      ⟨lp.single 2 0 r, by
        change (lp.single (E := fun _ : ℕ => ℝ) 2 0 r) 0 = r
        simp [lp.single_apply]⟩
    rw [(LinearMap.quotKerEquivOfSurjective coord0.toLinearMap hsurj).finrank_eq,
      Module.finrank_self]

private lemma upper_bound :
    ∃ S : Set (Set L2),
      (∀ H ∈ S, IsHyperplane H) ∧ ⋃₀ S = Set.univ ∧ Cardinal.mk S = Cardinal.continuum := by
  let f : ℝ → Set L2 := fun c => {x : L2 | x 0 = c}
  refine ⟨Set.range f, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    exact isHyperplane_coord0 c
  · exact Set.eq_univ_iff_forall.mpr fun x => Set.mem_sUnion.mpr ⟨f (x 0), ⟨x 0, rfl⟩, rfl⟩
  · have hfinj : Function.Injective f := by
      intro c₁ c₂ h
      have hmem : lp.single 2 0 c₁ ∈ f c₁ := by simp [f, lp.single_apply]
      rw [h] at hmem
      simpa [f, lp.single_apply] using hmem
    rw [Cardinal.mk_range_eq f hfinj, Cardinal.mk_real]

private lemma hyperplane_subset_levelSet {H : Set L2} (hH : IsHyperplane H) :
    ∃ (φ : L2 →L[ℝ] ℝ) (c : ℝ), φ ≠ 0 ∧ ∀ x ∈ H, φ x = c := by
  rcases hH with ⟨A, hAH, ⟨x₀, hx₀H⟩, hclosed, hdim⟩
  have hx₀A : x₀ ∈ A := by rwa [← SetLike.mem_coe, hAH]
  let W : Submodule ℝ L2 := A.direction
  have hW_pre : (W : Set L2) = (fun v => v + x₀) ⁻¹' H := by
    ext v
    simp only [SetLike.mem_coe, Set.mem_preimage, ← hAH, W]
    exact (AffineSubspace.vadd_mem_iff_mem_direction v hx₀A).symm
  have hW_closed : IsClosed (W : Set L2) := by
    rw [hW_pre]
    exact hclosed.preimage (continuous_id.add continuous_const)
  have hW_ne_top : W ≠ ⊤ := by
    intro htop
    have : Subsingleton (L2 ⧸ W) := Submodule.Quotient.subsingleton_iff.mpr htop
    have h0 : Module.finrank ℝ (L2 ⧸ W) = 0 := Module.finrank_zero_of_subsingleton
    exact absurd (h0.symm.trans hdim) (by decide)
  have hy_ex : ∃ y : L2, y ∉ (W : Set L2) := by
    by_contra hall
    apply hW_ne_top
    ext y
    simp only [Submodule.mem_top, iff_true]
    exact Classical.byContradiction fun hy => hall ⟨y, hy⟩
  rcases hy_ex with ⟨y, hy⟩
  rcases geometric_hahn_banach_closed_point W.convex hW_closed hy with ⟨φ, u, hWu, huy⟩
  have hu_pos : 0 < u := by
    have h0 := hWu 0 W.zero_mem
    rwa [map_zero] at h0
  have hφ_ne : φ ≠ 0 := by
    intro h0
    rw [h0, zero_apply] at huy
    linarith
  have hφW : ∀ w ∈ W, φ w = 0 := by
    intro w hw
    by_contra hne
    have hmem : (u / φ w) • w ∈ W := W.smul_mem _ hw
    have hlt := hWu _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ u hne] at hlt
    exact lt_irrefl u hlt
  refine ⟨φ, φ x₀, hφ_ne, fun x hxH => ?_⟩
  have hxA : x ∈ A := by rwa [← SetLike.mem_coe, hAH]
  have hv : x - x₀ ∈ W := AffineSubspace.vsub_mem_direction hxA hx₀A
  have h0 := hφW (x - x₀) hv
  rw [map_sub, sub_eq_zero] at h0
  exact h0

private lemma memℓp_moment {t : ℝ} (ht : |t| < 1) : Memℓp (fun n : ℕ => t ^ (n + 1)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  have h2 : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2]
  have hsq : |t| ^ 2 < 1 := by nlinarith [abs_nonneg t]
  have hgeom : Summable fun n : ℕ => (|t| ^ 2) * (|t| ^ 2) ^ n :=
    (summable_geometric_of_lt_one (sq_nonneg _) hsq).mul_left (|t| ^ 2)
  refine hgeom.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_pow, Real.rpow_two, ← pow_mul, ← pow_mul, ← pow_add]
  ring

private def gamma (t : ℝ) : L2 :=
  if ht : |t| < 1 then ⟨fun n => t ^ (n + 1), memℓp_moment ht⟩ else 0

private lemma gamma_apply {t : ℝ} (ht : |t| < 1) (n : ℕ) : (gamma t) n = t ^ (n + 1) := by
  simp [gamma, ht]

private lemma phi_gamma_eq_series_sum (φ : L2 →L[ℝ] ℝ) (c : ℝ) {t : ℝ} (ht : |t| < 1) :
    let b : ℕ → ℝ := fun m => match m with | 0 => -c | n + 1 => φ (lp.single 2 n 1)
    (FormalMultilinearSeries.ofScalars ℝ b).sum t = φ (gamma t) - c := by
  intro b
  have hs1 : HasSum (fun n : ℕ => lp.single 2 n ((gamma t) n)) (gamma t) :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) (gamma t)
  have hs2 : HasSum (fun n : ℕ => φ (lp.single 2 n ((gamma t) n))) (φ (gamma t)) :=
    φ.hasSum hs1
  have hs3 : HasSum (fun n : ℕ => b (n + 1) * t ^ (n + 1)) (φ (gamma t)) := by
    refine hs2.congr_fun fun n => ?_
    rw [gamma_apply ht n]
    have hsmul : lp.single (E := fun _ : ℕ => ℝ) 2 n (t ^ (n + 1)) =
        (t ^ (n + 1)) • lp.single 2 n (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, smul_eq_mul, mul_comm]
  have hs4 : HasSum (fun m : ℕ => b m * t ^ m) (b 0 * t ^ 0 + φ (gamma t)) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [Finset.sum_range_one] using hs3
  have hs5 : HasSum (fun m : ℕ => (FormalMultilinearSeries.ofScalars ℝ b m) (fun _ => t))
      (φ (gamma t) - c) := by
    have hval : b 0 * t ^ 0 + φ (gamma t) = φ (gamma t) - c := by
      simp only [b, pow_zero, mul_one]
      ring
    rw [← hval]
    refine hs4.congr_fun fun m => ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  exact hs5.tsum_eq

private lemma finite_zeros_of_ne_zero {φ : L2 →L[ℝ] ℝ} (hφ : φ ≠ 0) (c : ℝ) :
    {t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) | φ (gamma t) = c}.Finite := by
  set Z : Set ℝ := {t ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) | φ (gamma t) = c}
  by_contra hinf
  have hZinf : Z.Infinite := hinf
  let b : ℕ → ℝ := fun m => match m with | 0 => -c | n + 1 => φ (lp.single 2 n 1)
  let p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ b
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have hbound : ∀ m : ℕ, ‖p m‖ * ((1 : NNReal) : ℝ) ^ m ≤ max ‖c‖ ‖φ‖ := by
      intro m
      rw [NNReal.coe_one, one_pow, mul_one, FormalMultilinearSeries.ofScalars_norm]
      cases m with
      | zero =>
        simp only [b, norm_neg]
        exact le_max_left _ _
      | succ n =>
        simp only [b]
        calc ‖φ (lp.single 2 n (1 : ℝ))‖
            ≤ ‖φ‖ * ‖lp.single (E := fun _ : ℕ => ℝ) 2 n (1 : ℝ)‖ := φ.le_opNorm _
          _ = ‖φ‖ := by rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), norm_one, mul_one]
          _ ≤ max ‖c‖ ‖φ‖ := le_max_right _ _
    simpa using p.le_radius_of_bound (max ‖c‖ ‖φ‖) hbound
  have hp_pos : 0 < p.radius := lt_of_lt_of_le (by norm_num) hrad
  have hball : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall hp_pos).mono (by norm_num) hrad
  have hanal : AnalyticOnNhd ℝ p.sum (Metric.eball 0 1) := hball.analyticOnNhd
  rcases hZinf.exists_accPt_of_subset_isCompact isCompact_Icc (fun _ ht => ht.1) with
    ⟨t₀, ht₀I, hacc⟩
  have ht₀_ball : t₀ ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero]
    have habs : |t₀| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht₀I.1, ht₀I.2]
    exact (ENNReal.ofReal_lt_one).mpr habs
  have hfreqZ : ∃ᶠ t in nhdsWithin t₀ {t₀}ᶜ, t ∈ Z := by
    rw [Filter.frequently_iff_neBot]
    have hc := accPt_iff_clusterPt.mp hacc
    rw [ClusterPt, ← inf_assoc] at hc
    exact hc
  have hfreq0 : ∃ᶠ t in nhdsWithin t₀ {t₀}ᶜ, p.sum t = 0 := by
    refine hfreqZ.mono fun t ht => ?_
    have habs : |t| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [ht.1.1, ht.1.2]
    rw [phi_gamma_eq_series_sum φ c habs, ht.2, sub_self]
  have heqOn : Set.EqOn p.sum 0 (Metric.eball 0 1) :=
    hanal.eqOn_zero_of_preconnected_of_frequently_eq_zero
      (convex_eball 0 1).isPreconnected ht₀_ball hfreq0
  have hevEq : p.sum =ᶠ[nhds 0] (fun _ => (0 : ℝ)) :=
    Filter.eventuallyEq_of_mem (Metric.eball_mem_nhds 0 (by norm_num)) heqOn
  have hp_zero : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℝ)) p 0 :=
    hball.hasFPowerSeriesAt.congr hevEq
  have h0_zero : HasFPowerSeriesAt (fun _ : ℝ => (0 : ℝ))
      (constFormalMultilinearSeries ℝ ℝ (0 : ℝ)) 0 :=
    hasFPowerSeriesAt_const
  have hp_eq : p = constFormalMultilinearSeries ℝ ℝ (0 : ℝ) :=
    hp_zero.eq_formalMultilinearSeries h0_zero
  have hbasis : ∀ n : ℕ, φ (lp.single 2 n (1 : ℝ)) = 0 := by
    intro n
    have h1 := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℝ => q (n + 1) (fun _ => (1 : ℝ)))
      hp_eq
    simpa [p, b, FormalMultilinearSeries.ofScalars_apply_eq, constFormalMultilinearSeries] using h1
  apply hφ
  ext x
  have hs1 : HasSum (fun n : ℕ => lp.single 2 n (x n)) x :=
    lp.hasSum_single (by norm_num : (2 : ENNReal) ≠ ⊤) x
  have hs2 : HasSum (fun n : ℕ => φ (lp.single 2 n (x n))) (φ x) := φ.hasSum hs1
  have hzero : HasSum (fun _ : ℕ => (0 : ℝ)) (φ x) := by
    refine hs2.congr_fun fun n => ?_
    have hsmul : lp.single (E := fun _ : ℕ => ℝ) 2 n (x n) =
        (x n) • lp.single 2 n (1 : ℝ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [hsmul, map_smul, hbasis n, smul_zero]
  exact hzero.unique hasSum_zero

private lemma lower_bound (S : Set (Set L2)) (hS : ∀ H ∈ S, IsHyperplane H)
    (hcov : ⋃₀ S = Set.univ) : Cardinal.continuum ≤ Cardinal.mk S := by
  let I : Set ℝ := Set.Icc (1 / 4 : ℝ) (1 / 2)
  have hsub : I ⊆ ⋃ H ∈ S, {t ∈ I | gamma t ∈ H} := by
    intro t htI
    have hmem : gamma t ∈ ⋃₀ S := by rw [hcov]; trivial
    rcases Set.mem_sUnion.mp hmem with ⟨H, hHS, htH⟩
    exact Set.mem_biUnion hHS ⟨htI, htH⟩
  have hfin : ∀ H : S, ({t ∈ I | gamma t ∈ (H : Set L2)}).Finite := by
    rintro ⟨H, hHS⟩
    rcases hyperplane_subset_levelSet (hS H hHS) with ⟨φ, c, hφ, hlevel⟩
    exact (finite_zeros_of_ne_zero hφ c).subset fun t ⟨htI, htH⟩ => ⟨htI, hlevel _ htH⟩
  have h1 : Cardinal.continuum ≤ Cardinal.mk (⋃ H ∈ S, {t ∈ I | gamma t ∈ H}) := by
    rw [← Cardinal.mk_Icc_real (by norm_num : (1 / 4 : ℝ) < 1 / 2)]
    exact Cardinal.mk_le_mk_of_subset hsub
  have h2 : Cardinal.mk (⋃ H ∈ S, {t ∈ I | gamma t ∈ H}) ≤ Cardinal.mk S * Cardinal.aleph0 := by
    calc Cardinal.mk (⋃ H ∈ S, {t ∈ I | gamma t ∈ H})
        ≤ Cardinal.mk S * ⨆ H : S, Cardinal.mk ↑({t ∈ I | gamma t ∈ (H : Set L2)}) :=
          Cardinal.mk_biUnion_le (fun H => {t ∈ I | gamma t ∈ H}) S
      _ ≤ Cardinal.mk S * Cardinal.aleph0 := by
          gcongr
          exact ciSup_le' fun H => (hfin H).lt_aleph0.le
  have hcont : Cardinal.continuum ≤ Cardinal.mk S * Cardinal.aleph0 := h1.trans h2
  by_cases hinf : Cardinal.aleph0 ≤ Cardinal.mk S
  · rwa [Cardinal.mul_eq_max hinf le_rfl, max_eq_left hinf] at hcont
  · have hle : Cardinal.mk S ≤ Cardinal.aleph0 := le_of_not_ge hinf
    have hsmall : Cardinal.mk S * Cardinal.aleph0 ≤ Cardinal.aleph0 := by
      calc Cardinal.mk S * Cardinal.aleph0
          ≤ Cardinal.aleph0 * Cardinal.aleph0 := by gcongr
        _ = Cardinal.aleph0 := Cardinal.aleph0_mul_aleph0
    exact absurd (hcont.trans hsmall) (not_le_of_gt Cardinal.aleph0_lt_continuum)

end OMA.Mo330311

theorem OMA.solution : type_of% @OMA.S_mo_330311.main :=
  ⟨OMA.Mo330311.upper_bound, OMA.Mo330311.lower_bound⟩
