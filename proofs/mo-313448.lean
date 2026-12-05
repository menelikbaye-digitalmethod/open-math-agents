import OMAStatements.S_mo_313448

open Topology OMA.S_mo_313448

theorem OMA.solution : type_of% @OMA.S_mo_313448.main := by
  intro (_ : LocallyCompactSpace Chars)
  let ev : Chars → Torus := fun f => f.1 ()
  have hev : Continuous ev := (continuous_eval_const ()).comp continuous_subtype_val
  let mk : Torus → C(Unit, Torus) := ContinuousMap.const Unit
  have hmk : Continuous mk := ContinuousMap.continuous_const'
  have hmem_chars : ∀ x : Torus, x ∈ AddCommGroup.torsion Torus →
      ∀ a b : Unit, mk x (a + b) - mk x a - mk x b ∈ AddCommGroup.torsion Torus := by
    intro x hx _ _
    change x - x - x ∈ AddCommGroup.torsion Torus
    rw [sub_self, zero_sub]
    exact neg_mem hx
  let z : Chars := ⟨mk 0, hmem_chars 0 (zero_mem _)⟩
  obtain ⟨K, hKc, hKz⟩ := exists_compact_mem_nhds z
  obtain ⟨W, hWK, hWo, hzW⟩ := mem_nhds_iff.mp hKz
  obtain ⟨U₀, hU₀, hW_eq⟩ := isOpen_induced_iff.mp hWo
  let U : Set Torus := mk ⁻¹' U₀
  have hUo : IsOpen U := hU₀.preimage hmk
  have h0U : (0 : Torus) ∈ U := by
    have hz0 : z ∈ Subtype.val ⁻¹' U₀ := by
      rw [hW_eq]
      exact hzW
    exact hz0
  have hUsub : ∀ x : Torus, x ∈ U → x ∈ AddCommGroup.torsion Torus → x ∈ ev '' K := by
    intro x hxU hxt
    refine ⟨⟨mk x, hmem_chars x hxt⟩, hWK ?_, rfl⟩
    rw [← hW_eq]
    exact hxU
  have hKclosed : IsClosed (ev '' K) := (hKc.image hev).isClosed
  let π : ℝ → Torus := QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))
  have hπ : Continuous π := AddCircle.continuous_mk' (1 : ℝ)
  have hUR : IsOpen (π ⁻¹' U) := hUo.preimage hπ
  have h0UR : (0 : ℝ) ∈ π ⁻¹' U := by
    change ((0 : ℝ) : Torus) ∈ U
    rw [AddCircle.coe_zero]
    exact h0U
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hUR 0 h0UR
  obtain ⟨r, hrirr, hr0, hrε⟩ := exists_irrational_btwn hε
  have hr_not : π r ∉ ev '' K := by
    rintro ⟨f, _, hf⟩
    have hft : f.1 () ∈ AddCommGroup.torsion Torus := by
      have h1 := f.2 () ()
      have h2 : f.1 (() + ()) - f.1 () - f.1 () = -f.1 () := by
        change f.1 () - f.1 () - f.1 () = -f.1 ()
        rw [sub_self, zero_sub]
      rw [h2] at h1
      simpa only [neg_neg] using neg_mem h1
    have hrt : π r ∈ AddCommGroup.torsion Torus := hf ▸ hft
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero] at hrt
    obtain ⟨m, hm, hmr⟩ := hrt
    change m • (r : Torus) = 0 at hmr
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff (1 : ℝ)] at hmr
    obtain ⟨k, hk⟩ := hmr
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hk
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    apply hrirr
    refine ⟨(k : ℚ) / (m : ℚ), ?_⟩
    rw [Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, div_eq_iff hm0, mul_comm]
    exact hk
  have hopen : IsOpen ((π ⁻¹' (ev '' K))ᶜ ∩ Metric.ball (0 : ℝ) ε) :=
    (hKclosed.preimage hπ).isOpen_compl.inter Metric.isOpen_ball
  have hrmem : r ∈ (π ⁻¹' (ev '' K))ᶜ ∩ Metric.ball (0 : ℝ) ε := by
    refine ⟨hr_not, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr0]
    exact hrε
  obtain ⟨δ, hδ, hball_r⟩ := Metric.isOpen_iff.mp hopen r hrmem
  obtain ⟨q, hqr1, hqr2⟩ := exists_rat_btwn (lt_add_of_pos_right r hδ)
  have hqmem : (q : ℝ) ∈ Metric.ball r δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hqr1)]
    linarith
  obtain ⟨hqnot, hqball⟩ := hball_r hqmem
  have hqt : π (q : ℝ) ∈ AddCommGroup.torsion Torus := by
    rw [AddCommGroup.mem_torsion, isOfFinAddOrder_iff_nsmul_eq_zero]
    refine ⟨q.den, q.den_pos, ?_⟩
    change q.den • ((q : ℝ) : Torus) = 0
    rw [← AddCircle.coe_nsmul, AddCircle.coe_eq_zero_iff (1 : ℝ)]
    refine ⟨q.num, ?_⟩
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul, Rat.cast_def]
    exact (mul_div_cancel₀ (q.num : ℝ) (Nat.cast_ne_zero.mpr q.den_pos.ne')).symm
  exact hqnot (hUsub (π (q : ℝ)) (hball hqball) hqt)
