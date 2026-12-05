import OMAStatements.S_mo_395855

/-!
# Biconjugate of a quasiconvex lower semi-continuous function

Proof of `OMA.S_mo_395855.main`:
For any finite-dimensional real inner product space `E` and any quasiconvex lower
semicontinuous `f : E → ENNReal` with bounded effective domain `C = {x | f x ≠ ⊤}` and
`f 0 = ⊤`, we prove by strong induction on `Module.finrank ℝ E` that for every `M : ℝ`,
there exists `w : E →L[ℝ] ℝ` such that `((w x + M : ℝ) : EReal) ≤ (f x : EReal)` for all
`x : E`. Taking the pointwise supremum over all such continuous affine minorants (`f**`)
yields a convex lower semicontinuous `g : E → EReal` with `g ≤ f` and `g 0 = ⊤`.
-/

namespace OMA.P_mo_395855

private lemma effDom_convex {E : Type} [AddCommGroup E] [Module ℝ E]
    {f : E → ENNReal} (hf : OMA.S_mo_395855.Quasiconvex f) :
    Convex ℝ {x : E | f x ≠ ⊤} := by
  intro x hx y hy a b ha hb hab
  have hlt_x : f x < ⊤ := lt_top_iff_ne_top.2 hx
  have hlt_y : f y < ⊤ := lt_top_iff_ne_top.2 hy
  let r : ENNReal := max (f x) (f y)
  have hr_top : r < ⊤ := max_lt hlt_x hlt_y
  have hmem : a • x + b • y ∈ {z : E | f z ≤ r} :=
    hf r (le_max_left (f x) (f y)) (le_max_right (f x) (f y)) ha hb hab
  exact ne_of_lt (lt_of_le_of_lt hmem hr_top)

private lemma isCompact_sublevel {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → ENNReal} (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x : E | f x ≠ ⊤}) (T : ℝ) :
    IsCompact {x : E | f x ≤ ENNReal.ofReal T} := by
  have hclosed : IsClosed {x : E | f x ≤ ENNReal.ofReal T} :=
    hlsc.isClosed_preimage (ENNReal.ofReal T)
  have hsub : {x : E | f x ≤ ENNReal.ofReal T} ⊆ {x : E | f x ≠ ⊤} :=
    fun _ hx => ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx
  exact Metric.isCompact_of_isClosed_isBounded hclosed (hbdd.subset hsub)

private lemma isOpen_affine_lt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ENNReal} (hlsc : LowerSemicontinuous f) (w : E →L[ℝ] ℝ) (M : ℝ) :
    IsOpen {x : E | ((w x + M : ℝ) : EReal) < (f x : EReal)} := by
  rw [isOpen_iff_mem_nhds]
  intro x₀ hx₀
  by_cases hneg : w x₀ + M < 0
  · have hopen : IsOpen {x : E | w x + M < 0} :=
      isOpen_lt (w.continuous.add continuous_const) continuous_const
    refine Filter.mem_of_superset (hopen.mem_nhds hneg) fun x hx => ?_
    have hx_lt : ((w x + M : ℝ) : EReal) < (0 : EReal) := EReal.coe_lt_coe_iff.2 hx
    have h0_le : (0 : EReal) ≤ (f x : EReal) := by
      rw [← EReal.coe_ennreal_zero]
      exact EReal.coe_ennreal_le_coe_ennreal_iff.2 zero_le
    exact lt_of_lt_of_le hx_lt h0_le
  · push Not at hneg
    obtain ⟨q, hq1, hq2⟩ : ∃ q : ℝ, w x₀ + M < q ∧ (q : EReal) < (f x₀ : EReal) := by
      cases hfx : f x₀ with
      | top =>
        refine ⟨w x₀ + M + 1, by linarith, ?_⟩
        rw [EReal.coe_ennreal_top]
        exact EReal.coe_lt_top _
      | coe r =>
        have hfx' : ((w x₀ + M : ℝ) : EReal) < ((r : ℝ) : EReal) := by
          change ((w x₀ + M : ℝ) : EReal) < (((r : ENNReal) : EReal))
          rw [← hfx]
          exact hx₀
        have hr_gt : w x₀ + M < (r : ℝ) := EReal.coe_lt_coe_iff.1 hfx'
        refine ⟨(w x₀ + M + (r : ℝ)) / 2, by linarith, ?_⟩
        rw [EReal.coe_nnreal_eq_coe_real]
        exact EReal.coe_lt_coe_iff.2 (by linarith)
    have hq_pos : 0 ≤ q := le_trans hneg hq1.le
    have hq_enn : ENNReal.ofReal q < f x₀ := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hq_pos]
      exact hq2
    have hopen1 : IsOpen {x : E | w x + M < q} :=
      isOpen_lt (w.continuous.add continuous_const) continuous_const
    have hopen2 : IsOpen {x : E | ENNReal.ofReal q < f x} :=
      hlsc.isOpen_preimage (ENNReal.ofReal q)
    refine Filter.mem_of_superset ((hopen1.inter hopen2).mem_nhds ⟨hq1, hq_enn⟩) fun x hx => ?_
    have h1 : ((w x + M : ℝ) : EReal) < (q : EReal) := EReal.coe_lt_coe_iff.2 hx.1
    have h2 : (q : EReal) < (f x : EReal) := by
      rw [← max_eq_left hq_pos, ← EReal.coe_ennreal_ofReal]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hx.2
    exact lt_trans h1 h2

private lemma nonempty_interior_of_span_top_zero_mem_closure
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {C : Set E} (hC : Convex ℝ C) (hCne : C.Nonempty) (h0C : (0 : E) ∉ C)
    (hspan : Submodule.span ℝ C = ⊤) (h0cl : (0 : E) ∈ closure C) :
    (interior C).Nonempty := by
  rw [hC.interior_nonempty_iff_affineSpan_eq_top]
  obtain ⟨b, hbC, hb_span_eq, hb_li⟩ := exists_linearIndependent ℝ C
  have hb_span : Submodule.span ℝ b = ⊤ := hb_span_eq.trans hspan
  have hne_b : b.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, Submodule.span_empty] at hb_span
    obtain ⟨c, hc⟩ := hCne
    have hc0 : c = 0 := by
      have : c ∈ (⊥ : Submodule ℝ E) := hb_span.symm ▸ Submodule.mem_top
      simpa using this
    exact h0C (hc0 ▸ hc)
  have h0_not_aff : (0 : E) ∉ affineSpan ℝ b := by
    intro h0aff
    rw [← Subtype.range_coe (s := b), mem_affineSpan_iff_eq_affineCombination] at h0aff
    rcases h0aff with ⟨s, w, hw_sum, hcomb⟩
    have hlin : (∑ i ∈ s, w i • (i : E)) = 0 := by
      simpa [Finset.affineCombination_eq_linear_combination _ _ _ hw_sum] using hcomb.symm
    have hw0 := linearIndependent_iff'.1 hb_li s w hlin
    have hsum0 : (∑ i ∈ s, w i) = 0 := Finset.sum_eq_zero hw0
    linarith
  have hclosed_aff : IsClosed (affineSpan ℝ b : Set E) :=
    AffineSubspace.closed_of_finiteDimensional _
  have hmem_compl : (affineSpan ℝ b : Set E)ᶜ ∈ nhds (0 : E) :=
    hclosed_aff.isOpen_compl.mem_nhds h0_not_aff
  obtain ⟨c₀, hc₀_compl, hc₀C⟩ := mem_closure_iff_nhds.1 h0cl _ hmem_compl
  obtain ⟨i₀, hi₀b⟩ := hne_b
  have hvec_sup : vectorSpan ℝ b ⊔ Submodule.span ℝ {i₀} = ⊤ := by
    rw [eq_top_iff, ← hb_span, Submodule.span_le]
    intro x hx
    have hv : x -ᵥ i₀ ∈ vectorSpan ℝ b := vsub_mem_vectorSpan ℝ hx hi₀b
    have hi : i₀ ∈ Submodule.span ℝ {i₀} := Submodule.subset_span (Set.mem_singleton i₀)
    have hadd : (x -ᵥ i₀) + i₀ = x := sub_add_cancel x i₀
    rw [← hadd]
    exact Submodule.add_mem_sup hv hi
  have hc₀_sup : c₀ ∈ vectorSpan ℝ b ⊔ Submodule.span ℝ {i₀} := hvec_sup.symm ▸ Submodule.mem_top
  rcases Submodule.mem_sup.1 hc₀_sup with ⟨v, hv, y, hy, hvy⟩
  rcases Submodule.mem_span_singleton.1 hy with ⟨α, rfl⟩
  have hα_ne : α ≠ 1 := by
    rintro rfl
    apply hc₀_compl
    have hi₀_aff : i₀ ∈ affineSpan ℝ b := subset_affineSpan ℝ b hi₀b
    have hv_dir : v ∈ (affineSpan ℝ b).direction := by
      rw [direction_affineSpan]
      exact hv
    have hmem : v +ᵥ i₀ ∈ affineSpan ℝ b := AffineSubspace.vadd_mem_of_mem_direction hv_dir hi₀_aff
    have heq : v +ᵥ i₀ = c₀ := by simpa [vadd_eq_add] using hvy
    exact heq ▸ hmem
  have hsub_ne : α - 1 ≠ 0 := sub_ne_zero.2 hα_ne
  have hmem_ins_v : v ∈ vectorSpan ℝ (insert c₀ b) :=
    vectorSpan_mono ℝ (Set.subset_insert c₀ b) hv
  have hmem_ins_c : c₀ -ᵥ i₀ ∈ vectorSpan ℝ (insert c₀ b) :=
    vsub_mem_vectorSpan ℝ (Set.mem_insert c₀ b) (Set.mem_insert_of_mem c₀ hi₀b)
  have hi₀_mem : i₀ ∈ vectorSpan ℝ (insert c₀ b) := by
    have hcomb : (α - 1) • i₀ = (c₀ -ᵥ i₀) - v := by
      rw [← hvy, vsub_eq_sub, sub_smul, one_smul]
      abel
    have hsm : (α - 1)⁻¹ • ((α - 1) • i₀) = i₀ := inv_smul_smul₀ hsub_ne i₀
    rw [← hsm, hcomb]
    exact Submodule.smul_mem _ _ (Submodule.sub_mem _ hmem_ins_c hmem_ins_v)
  have hvec_top : vectorSpan ℝ (insert c₀ b) = ⊤ := by
    rw [eq_top_iff, ← hvec_sup]
    refine sup_le (vectorSpan_mono ℝ (Set.subset_insert c₀ b)) ?_
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact hi₀_mem
  have hdir_top : (affineSpan ℝ C).direction = ⊤ := by
    rw [direction_affineSpan, eq_top_iff, ← hvec_top]
    exact vectorSpan_mono ℝ (Set.insert_subset_iff.2 ⟨hc₀C, hbC⟩)
  obtain ⟨c, hc⟩ := hCne
  exact (AffineSubspace.direction_eq_top_iff_of_nonempty ⟨c, subset_affineSpan ℝ C hc⟩).1 hdir_top

private lemma exists_dual_functional_step
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ih : ∀ (E' : Type) [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'],
      Module.finrank ℝ E' < Module.finrank ℝ E →
      ∀ (f' : E' → ENNReal),
        OMA.S_mo_395855.Quasiconvex f' → LowerSemicontinuous f' →
        Bornology.IsBounded {x : E' | f' x ≠ ⊤} → f' 0 = ⊤ →
        ∀ M : ℝ, ∃ w : E' →L[ℝ] ℝ, ∀ x : E', ((w x + M : ℝ) : EReal) ≤ (f' x : EReal))
    {f : E → ENNReal} (hq : OMA.S_mo_395855.Quasiconvex f)
    (hlsc : LowerSemicontinuous f)
    (hbdd : Bornology.IsBounded {x : E | f x ≠ ⊤})
    (hf0 : f 0 = ⊤) (M : ℝ) :
    ∃ w : E →L[ℝ] ℝ, ∀ x : E, ((w x + M : ℝ) : EReal) ≤ (f x : EReal) := by
  let C : Set E := {x : E | f x ≠ ⊤}
  have hCconv : Convex ℝ C := effDom_convex hq
  have h0C : (0 : E) ∉ C := by simp [C, hf0]
  by_cases hCne : C.Nonempty
  · by_cases hspan : Submodule.span ℝ C = ⊤
    · by_cases h0cl : (0 : E) ∈ closure C
      · have hCint : (interior C).Nonempty :=
          nonempty_interior_of_span_top_zero_mem_closure hCconv hCne h0C hspan h0cl
        have h0int : (0 : E) ∉ interior C := fun h => h0C (interior_subset h)
        obtain ⟨v₀, hv₀_ne, hv₀_le⟩ :=
          geometric_hahn_banach_of_nonempty_interior_point hCconv h0int hCint
        let v : E →L[ℝ] ℝ := -v₀
        have hv_ne : v ≠ 0 := neg_ne_zero.2 hv₀_ne
        have hv_nonneg : ∀ x ∈ C, 0 ≤ v x := fun x hx => by
          have h := hv₀_le x hx
          simp only [map_zero] at h
          change 0 ≤ -v₀ x
          linarith
        let K : Submodule ℝ E := LinearMap.ker (v : E →ₗ[ℝ] ℝ)
        have hK_ne_top : K ≠ ⊤ := by
          intro htop
          apply hv_ne
          ext x
          have hx : x ∈ K := htop.symm ▸ Submodule.mem_top
          exact LinearMap.mem_ker.1 hx
        have hdimK : Module.finrank ℝ K < Module.finrank ℝ E :=
          Submodule.finrank_lt hK_ne_top
        let fK : K → ENNReal := fun y => f y.1
        have hqK : OMA.S_mo_395855.Quasiconvex fK := by
          intro r
          have heq : {y : K | fK y ≤ r} = K.subtype ⁻¹' {x : E | f x ≤ r} := rfl
          rw [heq]
          exact (hq r).linear_preimage K.subtype
        have hlscK : LowerSemicontinuous fK := hlsc.comp continuous_subtype_val
        have hbddK : Bornology.IsBounded {y : K | fK y ≠ ⊤} := by
          obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hbdd
          exact Metric.isBounded_iff.2 ⟨R, fun x hx y hy => hR hx hy⟩
        have hfK0 : fK 0 = ⊤ := hf0
        obtain ⟨wK, hwK⟩ := ih K hdimK fK hqK hlscK hbddK hfK0 (M + 1)
        have hclosedK : IsClosed (K : Set E) := Submodule.closed_of_finiteDimensional K
        have hcompK : CompleteSpace K := hclosedK.completeSpace_coe
        let w₀ : E →L[ℝ] ℝ := wK.comp K.orthogonalProjectionOnto
        have hw₀_eq : ∀ y : K, w₀ y.1 = wK y := fun y => by
          change wK (K.orthogonalProjectionOnto (y : E)) = wK y
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self y]
        have hcomp_cl : IsCompact (closure C) :=
          Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
        obtain ⟨x_max, _, hx_max⟩ := hcomp_cl.exists_isMaxOn hCne.closure w₀.continuous.continuousOn
        let B : ℝ := max (w₀ x_max) 0
        have hw₀_le_B : ∀ x ∈ C, w₀ x ≤ B := fun x hx =>
          le_trans (hx_max (subset_closure hx)) (le_max_left _ _)
        let T : ℝ := max (B + M) 1
        have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        have hBM_le_T : B + M ≤ T := le_max_left _ _
        let S_T : Set E := {x : E | f x ≤ ENNReal.ofReal T}
        have hcomp_ST : IsCompact S_T := isCompact_sublevel hlsc hbdd T
        let U : Set E := {x : E | ((w₀ x + M : ℝ) : EReal) < (f x : EReal)}
        have hopen_U : IsOpen U := isOpen_affine_lt hlsc w₀ M
        let K_bad : Set E := S_T \ U
        have hcomp_bad : IsCompact K_bad := hcomp_ST.diff hopen_U
        have hbad_pos : ∀ x ∈ K_bad, 0 < v x := by
          intro x hx
          have hx_ST : f x ≤ ENNReal.ofReal T := hx.1
          have hx_C : x ∈ C := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx_ST
          have hv_ge : 0 ≤ v x := hv_nonneg x hx_C
          rcases lt_or_eq_of_le hv_ge with hpos | heq0
          · exact hpos
          · exfalso
            have hxK : x ∈ K := LinearMap.mem_ker.2 heq0.symm
            have hw_lt : ((w₀ x + M : ℝ) : EReal) < ((wK ⟨x, hxK⟩ + (M + 1) : ℝ) : EReal) := by
              rw [hw₀_eq ⟨x, hxK⟩]
              exact EReal.coe_lt_coe_iff.2 (by linarith)
            have hw_le := hwK ⟨x, hxK⟩
            have hmemU : x ∈ U := lt_of_lt_of_le hw_lt hw_le
            exact hx.2 hmemU
        obtain ⟨L, hL_nonneg, hL_bound⟩ : ∃ L : ℝ, 0 ≤ L ∧
            ∀ x ∈ K_bad, w₀ x - L * v x + M ≤ 0 := by
          by_cases hbad_ne : K_bad.Nonempty
          · obtain ⟨x₁, hx₁_mem, hx₁_min⟩ :=
              hcomp_bad.exists_isMinOn hbad_ne v.continuous.continuousOn
            have hm_pos : 0 < v x₁ := hbad_pos x₁ hx₁_mem
            refine ⟨max 0 (T / v x₁), le_max_left _ _, fun x hx => ?_⟩
            have hv_ge : v x₁ ≤ v x := hx₁_min hx
            have hx_C : x ∈ C := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx.1
            have hwB : w₀ x ≤ B := hw₀_le_B x hx_C
            have hL_ge : T / v x₁ ≤ max 0 (T / v x₁) := le_max_right _ _
            have hmul : T ≤ max 0 (T / v x₁) * v x := by
              have h1 : T = (T / v x₁) * v x₁ := by field_simp [hm_pos.ne']
              calc
                T = (T / v x₁) * v x₁ := h1
                _ ≤ max 0 (T / v x₁) * v x₁ :=
                  mul_le_mul_of_nonneg_right hL_ge hm_pos.le
                _ ≤ max 0 (T / v x₁) * v x :=
                  mul_le_mul_of_nonneg_left hv_ge (le_max_left _ _)
            linarith
          · exact ⟨0, le_rfl, fun x hx => False.elim (hbad_ne ⟨x, hx⟩)⟩
        refine ⟨w₀ - L • v, fun x => ?_⟩
        by_cases hxC : x ∈ C
        · change ((w₀ x - L * v x + M : ℝ) : EReal) ≤ (f x : EReal)
          have hv_ge : 0 ≤ v x := hv_nonneg x hxC
          have hLv_ge : 0 ≤ L * v x := mul_nonneg hL_nonneg hv_ge
          by_cases hxST : x ∈ S_T
          · by_cases hxU : x ∈ U
            · have h1 : w₀ x - L * v x + M ≤ w₀ x + M := by linarith
              exact le_trans (EReal.coe_le_coe_iff.2 h1) hxU.le
            · have hxbad : x ∈ K_bad := ⟨hxST, hxU⟩
              have hle0 : w₀ x - L * v x + M ≤ 0 := hL_bound x hxbad
              have h0f : (0 : EReal) ≤ (f x : EReal) := by
                rw [← EReal.coe_ennreal_zero]
                exact EReal.coe_ennreal_le_coe_ennreal_iff.2 zero_le
              exact le_trans (EReal.coe_le_coe_iff.2 hle0) h0f
          · have hT_lt : ENNReal.ofReal T < f x := lt_of_not_ge hxST
            have h1 : w₀ x - L * v x + M ≤ T := by
              have hwB : w₀ x ≤ B := hw₀_le_B x hxC
              linarith
            have hTf : (T : EReal) ≤ (f x : EReal) := by
              rw [← max_eq_left hT_pos.le, ← EReal.coe_ennreal_ofReal]
              exact EReal.coe_ennreal_le_coe_ennreal_iff.2 hT_lt.le
            exact le_trans (EReal.coe_le_coe_iff.2 h1) hTf
        · have hfx_top : f x = ⊤ := not_not.1 hxC
          rw [hfx_top, EReal.coe_ennreal_top]
          exact le_top
      · obtain ⟨v, u, hv0, hvu⟩ :=
          geometric_hahn_banach_point_closed hCconv.closure isClosed_closure h0cl
        simp only [map_zero] at hv0
        have hu_pos : 0 < u := hv0
        let c : ℝ := max M 0 / u
        refine ⟨(-c) • v, fun x => ?_⟩
        by_cases hxC : x ∈ C
        · have hvx : u < v x := hvu x (subset_closure hxC)
          have hc_nonneg : 0 ≤ c := div_nonneg (le_max_right _ _) hu_pos.le
          have hcv : M ≤ c * v x := by
            have hM_le : M ≤ c * u := by
              have hcu : c * u = max M 0 := by
                simp only [c]
                field_simp [hu_pos.ne']
              rw [hcu]
              exact le_max_left _ _
            have hcu_le : c * u ≤ c * v x := mul_le_mul_of_nonneg_left hvx.le hc_nonneg
            linarith
          have hle0 : (-c) * v x + M ≤ 0 := by linarith
          have h0f : (0 : EReal) ≤ (f x : EReal) := by
            rw [← EReal.coe_ennreal_zero]
            exact EReal.coe_ennreal_le_coe_ennreal_iff.2 zero_le
          change ((-c * v x + M : ℝ) : EReal) ≤ (f x : EReal)
          exact le_trans (EReal.coe_le_coe_iff.2 hle0) h0f
        · have hfx_top : f x = ⊤ := not_not.1 hxC
          rw [hfx_top, EReal.coe_ennreal_top]
          exact le_top
    · let S : Submodule ℝ E := Submodule.span ℝ C
      have hdimS : Module.finrank ℝ S < Module.finrank ℝ E := Submodule.finrank_lt hspan
      let fS : S → ENNReal := fun y => f y.1
      have hqS : OMA.S_mo_395855.Quasiconvex fS := by
        intro r
        have heq : {y : S | fS y ≤ r} = S.subtype ⁻¹' {x : E | f x ≤ r} := rfl
        rw [heq]
        exact (hq r).linear_preimage S.subtype
      have hlscS : LowerSemicontinuous fS := hlsc.comp continuous_subtype_val
      have hbddS : Bornology.IsBounded {y : S | fS y ≠ ⊤} := by
        obtain ⟨R, hR⟩ := Metric.isBounded_iff.1 hbdd
        exact Metric.isBounded_iff.2 ⟨R, fun x hx y hy => hR hx hy⟩
      obtain ⟨wS, hwS⟩ := ih S hdimS fS hqS hlscS hbddS hf0 M
      have hclosedS : IsClosed (S : Set E) := Submodule.closed_of_finiteDimensional S
      have hcompS : CompleteSpace S := hclosedS.completeSpace_coe
      refine ⟨wS.comp S.orthogonalProjectionOnto, fun x => ?_⟩
      by_cases hxC : x ∈ C
      · have hxS : x ∈ S := Submodule.subset_span hxC
        have heq : (wS.comp S.orthogonalProjectionOnto) x = wS ⟨x, hxS⟩ := by
          change wS (S.orthogonalProjectionOnto ((⟨x, hxS⟩ : S) : E)) = wS ⟨x, hxS⟩
          rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self ⟨x, hxS⟩]
        rw [heq]
        exact hwS ⟨x, hxS⟩
      · have hfx_top : f x = ⊤ := not_not.1 hxC
        rw [hfx_top, EReal.coe_ennreal_top]
        exact le_top
  · refine ⟨0, fun x => ?_⟩
    have hx_not_C : x ∉ C := fun hx => hCne ⟨x, hx⟩
    have hfx_top : f x = ⊤ := not_not.1 hx_not_C
    rw [hfx_top, EReal.coe_ennreal_top]
    exact le_top

private lemma exists_dual_functional :
    ∀ (d : ℕ) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E ≤ d →
      ∀ (f : E → ENNReal),
        OMA.S_mo_395855.Quasiconvex f → LowerSemicontinuous f →
        Bornology.IsBounded {x : E | f x ≠ ⊤} → f 0 = ⊤ →
        ∀ M : ℝ, ∃ w : E →L[ℝ] ℝ, ∀ x : E, ((w x + M : ℝ) : EReal) ≤ (f x : EReal) := by
  intro d
  induction d with
  | zero =>
    intro E _ _ _ hd f hq hlsc hbdd hf0 M
    have hdim0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_le_zero hd
    have : Subsingleton E := Module.finrank_zero_iff.1 hdim0
    refine ⟨0, fun x => ?_⟩
    have hx0 : x = 0 := Subsingleton.elim x 0
    rw [hx0, hf0, EReal.coe_ennreal_top]
    exact le_top
  | succ d ih =>
    intro E _ _ _ hd f hq hlsc hbdd hf0 M
    refine exists_dual_functional_step (fun E' _ _ _ hdim => ih E' (by omega))
      hq hlsc hbdd hf0 M

end OMA.P_mo_395855

theorem OMA.solution : type_of% @OMA.S_mo_395855.main := by
  intro d f hq hlsc _ hbdd hf0
  let E := EuclideanSpace ℝ (Fin d)
  let Minorant := {p : (E →L[ℝ] ℝ) × ℝ // ∀ z : E, ((p.1 z + p.2 : ℝ) : EReal) ≤ (f z : EReal)}
  let g : E → EReal := fun x => ⨆ p : Minorant, ((p.1.1 x + p.1.2 : ℝ) : EReal)
  let hp0 : Minorant := ⟨(0, 0), fun z => by
    simp only [zero_apply, add_zero, EReal.coe_zero]
    rw [← EReal.coe_ennreal_zero]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.2 zero_le⟩
  have hg_nonneg : ∀ x : E, 0 ≤ g x := fun x => by
    refine le_trans ?_ (le_iSup (fun p : Minorant => ((p.1.1 x + p.1.2 : ℝ) : EReal)) hp0)
    simp [hp0]
  have hg_ne_bot : ∀ x : E, g x ≠ ⊥ := fun x hbot => by
    have h0 := hg_nonneg x
    rw [hbot] at h0
    exact not_lt_of_ge h0 EReal.bot_lt_zero
  have hg_conv : OMA.S_mo_395855.ERealConvex g := by
    refine ⟨hg_ne_bot, fun x y a b ha hb hab => ?_⟩
    refine iSup_le fun p => ?_
    have haff : ((p.1.1 (a • x + b • y) + p.1.2 : ℝ) : EReal) =
        (a : EReal) * ((p.1.1 x + p.1.2 : ℝ) : EReal) +
          (b : EReal) * ((p.1.1 y + p.1.2 : ℝ) : EReal) := by
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_eq_coe_iff]
      have hlin : p.1.1 (a • x + b • y) = a * p.1.1 x + b * p.1.1 y := by
        simp [map_add, map_smul, smul_eq_mul]
      rw [hlin]
      linear_combination -p.1.2 * hab
    rw [haff]
    have hx_le : ((p.1.1 x + p.1.2 : ℝ) : EReal) ≤ g x := le_iSup (fun q : Minorant =>
      ((q.1.1 x + q.1.2 : ℝ) : EReal)) p
    have hy_le : ((p.1.1 y + p.1.2 : ℝ) : EReal) ≤ g y := le_iSup (fun q : Minorant =>
      ((q.1.1 y + q.1.2 : ℝ) : EReal)) p
    have ha_ge : (0 : EReal) ≤ (a : EReal) := EReal.coe_nonneg.2 ha
    have hb_ge : (0 : EReal) ≤ (b : EReal) := EReal.coe_nonneg.2 hb
    exact add_le_add (mul_le_mul_of_nonneg_left hx_le ha_ge)
      (mul_le_mul_of_nonneg_left hy_le hb_ge)
  have hg_lsc : LowerSemicontinuous g := by
    refine lowerSemicontinuous_iSup fun p => ?_
    exact (continuous_coe_real_ereal.comp (p.1.1.continuous.add continuous_const)).lowerSemicontinuous
  have hg_le : ∀ x : E, g x ≤ (f x : EReal) := fun x => iSup_le fun p => p.2 x
  have hg_zero : g 0 = ⊤ := by
    rw [eq_top_iff]
    by_contra hlt
    have hnot : g 0 < ⊤ := lt_of_not_ge hlt
    obtain ⟨M, hM⟩ : ∃ M : ℝ, g 0 < (M : EReal) := by
      cases hg0 : g 0 with
      | bot => exact absurd hg0 (hg_ne_bot 0)
      | top => rw [hg0] at hnot; exact absurd hnot (lt_irrefl _)
      | coe r => exact ⟨r + 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    obtain ⟨w, hw⟩ := OMA.P_mo_395855.exists_dual_functional (Module.finrank ℝ E) E le_rfl
      f hq hlsc hbdd hf0 M
    let p : Minorant := ⟨(w, M), hw⟩
    have hle : (M : EReal) ≤ g 0 := by
      have hp_eq : (M : EReal) = ((p.1.1 0 + p.1.2 : ℝ) : EReal) := by simp [p]
      rw [hp_eq]
      exact le_iSup (fun q : Minorant => ((q.1.1 0 + q.1.2 : ℝ) : EReal)) p
    exact not_lt_of_ge hle hM
  exact ⟨g, hg_conv, hg_lsc, hg_le, hg_zero⟩
