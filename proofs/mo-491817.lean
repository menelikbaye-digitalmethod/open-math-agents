import OMAStatements.S_mo_491817
import Mathlib

namespace OMA_Proof_491817

open MeasureTheory CompactlySupported Filter Topology Set

section Helpers

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]

omit [T2Space X] in
lemma exists_compact_between_open {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (V K' : Set X), IsOpen V ∧ IsCompact K' ∧ K ⊆ V ∧ V ⊆ K' ∧ K' ⊆ U := by
  have hloc : ∀ x ∈ K, ∃ (Vx Kx : Set X), IsOpen Vx ∧ IsCompact Kx ∧ x ∈ Vx ∧ Vx ⊆ Kx ∧ Kx ⊆ U := by
    intro x hx
    obtain ⟨Kx, hKx_comp, hKx_int, hKx_sub⟩ := exists_compact_subset hU (hKU hx)
    exact ⟨interior Kx, Kx, isOpen_interior, hKx_comp, hKx_int, interior_subset, hKx_sub⟩
  choose Vx Kx hVx_open hKx_comp hx_in hVx_sub hKx_sub using hloc
  have hcov : K ⊆ ⋃ x : K, Vx x.1 x.2 := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hx_in x hx⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : K => Vx x.1 x.2)
    (fun x => hVx_open x.1 x.2) hcov
  refine ⟨⋃ x ∈ s, Vx x.1 x.2, ⋃ x ∈ s, Kx x.1 x.2,
    isOpen_biUnion (fun x _ => hVx_open x.1 x.2),
    s.isCompact_biUnion (fun x _ => hKx_comp x.1 x.2),
    hs,
    iUnion₂_mono (fun x _ => hVx_sub x.1 x.2),
    iUnion₂_subset (fun x _ => hKx_sub x.1 x.2)⟩

lemma exists_bump_in_open {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (χ : C_c(X, ℝ)) (V : Set X),
      IsOpen V ∧ K ⊆ V ∧ (∀ x ∈ V, χ x = 1) ∧ tsupport χ ⊆ U ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨V1, K1, hV1_open, hK1_comp, hKV1, hV1K1, hK1U⟩ := exists_compact_between_open hK hU hKU
  obtain ⟨V2, K2, hV2_open, hK2_comp, hK1V2, hV2K2, hK2U⟩ := exists_compact_between_open hK1_comp hU hK1U
  have hdisj : Disjoint K1 V2ᶜ := Set.disjoint_compl_right_iff_subset.mpr hK1V2
  obtain ⟨f, hf1, hf0, hf_cs, hf_Icc⟩ :=
    exists_continuous_one_zero_of_isCompact hK1_comp hV2_open.isClosed_compl hdisj
  let χ : C_c(X, ℝ) := ⟨f, hf_cs⟩
  refine ⟨χ, V1, hV1_open, hKV1, fun x hx => hf1 (hV1K1 hx), ?_, fun x => hf_Icc x⟩
  have hsupp : Function.support (χ : X → ℝ) ⊆ K2 := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hx2
    have hxV2 : x ∈ V2ᶜ := fun h => hx2 (hV2K2 h)
    exact hx (hf0 hxV2)
  exact (closure_minimal hsupp hK2_comp.isClosed).trans hK2U

omit [T2Space X] [LocallyCompactSpace X] in
lemma tsupport_sub_disjoint_of_eq_on_open {u w : C_c(X, ℝ)} {V : Set X}
    (hV : IsOpen V) (hsub : tsupport u ⊆ V) (hzero : ∀ x ∈ V, w x = 0) :
    Disjoint (tsupport u) (tsupport w) := by
  have hsupp : Function.support (w : X → ℝ) ⊆ Vᶜ := by
    intro x hx hxV
    exact hx (hzero x hxV)
  have htsupp : tsupport w ⊆ Vᶜ := closure_minimal hsupp hV.isClosed_compl
  exact Set.disjoint_left.mpr (fun x hxu hxw => htsupp hxw (hsub hxu))

lemma telescoping_sum_eq_one : ∀ (m : ℕ) (a : Fin m → ℝ),
    (∑ i : Fin m, (∏ j ∈ Finset.univ.filter (· < i), (1 - a j)) * a i) =
      1 - ∏ i : Fin m, (1 - a i) := by
  intro m
  induction m with
  | zero => intro a; simp
  | succ m ih =>
    intro a
    rw [Fin.sum_univ_castSucc, Fin.prod_univ_castSucc]
    have hfilt_last : Finset.univ.filter (fun j : Fin (m + 1) => j < Fin.last m) =
        Finset.univ.map Fin.castSuccEmb := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
      constructor
      · intro hj
        refine ⟨⟨j.val, hj⟩, ?_⟩
        ext; rfl
      · rintro ⟨k, rfl⟩
        exact k.isLt
    have hprod_last : ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < Fin.last m), (1 - a j) =
        ∏ j : Fin m, (1 - a j.castSucc) := by
      rw [hfilt_last, Finset.prod_map]
      rfl
    have hfilt_cast : ∀ i : Fin m,
        ∏ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j < i.castSucc), (1 - a j) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin m => j < i), (1 - a j.castSucc) := by
      intro i
      have hset : Finset.univ.filter (fun j : Fin (m + 1) => j < i.castSucc) =
          (Finset.univ.filter (fun j : Fin m => j < i)).map Fin.castSuccEmb := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, Fin.castSuccEmb_apply]
        constructor
        · intro hj
          have hlt : j.val < m := lt_trans hj i.isLt
          exact ⟨⟨j.val, hlt⟩, hj, by ext; rfl⟩
        · rintro ⟨k, hk, rfl⟩
          exact hk
      rw [hset, Finset.prod_map]
      rfl
    simp_rw [hfilt_cast]
    rw [ih (fun i => a i.castSucc), hprod_last]
    ring

noncomputable def posPart (w : C_c(X, ℝ)) : C_c(X, ℝ) :=
  { toFun := fun x => max (w x) 0
    continuous_toFun := w.continuous.max continuous_const
    hasCompactSupport' := by
      have hsub : Function.support (fun x => max (w x) 0) ⊆ tsupport w := by
        intro x hx
        rw [Function.mem_support] at hx
        apply subset_closure
        rw [Function.mem_support]
        intro hw0
        apply hx
        simp [hw0]
      exact w.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal hsub (isClosed_tsupport _)) }

noncomputable def negPart (w : C_c(X, ℝ)) : C_c(X, ℝ) :=
  posPart (-w)

omit [T2Space X] [LocallyCompactSpace X] in
lemma posPart_nonneg (w : C_c(X, ℝ)) (x : X) : 0 ≤ posPart w x := le_max_right _ _

omit [T2Space X] [LocallyCompactSpace X] in
lemma negPart_nonneg (w : C_c(X, ℝ)) (x : X) : 0 ≤ negPart w x := le_max_right _ _

omit [T2Space X] [LocallyCompactSpace X] in
lemma posPart_sub_negPart (w : C_c(X, ℝ)) : posPart w - negPart w = w := by
  ext x
  change max (w x) 0 - max (-w x) 0 = w x
  rcases le_total (w x) 0 with h | h
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring

end Helpers

section MainProof

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

lemma bilinear_eq_integral
    (B : C_c(X, ℝ) →ₗ[ℝ] C_c(X, ℝ) →ₗ[ℝ] ℝ)
    (hpos : ∀ u v : C_c(X, ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → 0 ≤ B u v)
    (hdisj : ∀ u v : C_c(X, ℝ), Disjoint (tsupport u) (tsupport v) → B u v = 0) :
    ∃ μ : Measure X, μ.Regular ∧ ∀ u v : C_c(X, ℝ), B u v = ∫ x, u x * v x ∂μ := by
  have hchi : ∀ u : C_c(X, ℝ), ∃ (χ : C_c(X, ℝ)) (V : Set X),
      IsOpen V ∧ tsupport u ⊆ V ∧ (∀ x ∈ V, χ x = 1) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
    intro u
    obtain ⟨χ, V, hV_open, hsub, h1, _, h01⟩ :=
      exists_bump_in_open u.hasCompactSupport isOpen_univ (subset_univ _)
    exact ⟨χ, V, hV_open, hsub, h1, h01⟩
  choose chi Vchi hVchi_open hVchi_sub hchi_one hchi_01 using hchi
  have hB_indep : ∀ (u ψ₁ ψ₂ : C_c(X, ℝ)) (V₁ V₂ : Set X),
      IsOpen V₁ → tsupport u ⊆ V₁ → (∀ x ∈ V₁, ψ₁ x = 1) →
      IsOpen V₂ → tsupport u ⊆ V₂ → (∀ x ∈ V₂, ψ₂ x = 1) →
      B u ψ₁ = B u ψ₂ := by
    intro u ψ₁ ψ₂ V₁ V₂ hV1 hsub1 h1 hV2 hsub2 h2
    have hzero : B u (ψ₁ - ψ₂) = 0 := by
      apply hdisj u (ψ₁ - ψ₂)
      refine tsupport_sub_disjoint_of_eq_on_open (hV1.inter hV2) (subset_inter hsub1 hsub2) ?_
      intro x ⟨hx1, hx2⟩
      simp [h1 x hx1, h2 x hx2]
    rw [map_sub] at hzero
    linarith
  let Λfun : C_c(X, ℝ) → ℝ := fun u => B u (chi u)
  have hΛ_eq : ∀ (u ψ : C_c(X, ℝ)) (V : Set X),
      IsOpen V → tsupport u ⊆ V → (∀ x ∈ V, ψ x = 1) → Λfun u = B u ψ := by
    intro u ψ V hV hsub h1
    exact hB_indep u (chi u) ψ (Vchi u) V (hVchi_open u) (hVchi_sub u) (hchi_one u) hV hsub h1
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := Λfun
      map_add' := by
        intro u v
        have hK : IsCompact (tsupport u ∪ tsupport v) := u.hasCompactSupport.union v.hasCompactSupport
        obtain ⟨ψ, V, hV_open, hsub, h1, _, _⟩ := exists_bump_in_open hK isOpen_univ (subset_univ _)
        have hsub_u : tsupport u ⊆ V := subset_union_left.trans hsub
        have hsub_v : tsupport v ⊆ V := subset_union_right.trans hsub
        have hsub_uv : tsupport (u + v) ⊆ V := (tsupport_add (f := u) (g := v)).trans hsub
        rw [hΛ_eq (u + v) ψ V hV_open hsub_uv h1, hΛ_eq u ψ V hV_open hsub_u h1,
          hΛ_eq v ψ V hV_open hsub_v h1, map_add, LinearMap.add_apply]
      map_smul' := by
        intro c u
        have hsub_cu : tsupport (c • u) ⊆ Vchi u :=
          (tsupport_smul_subset_right (fun _ => c) (u : X → ℝ)).trans (hVchi_sub u)
        rw [RingHom.id_apply, smul_eq_mul, hΛ_eq (c • u) (chi u) (Vchi u) (hVchi_open u) hsub_cu (hchi_one u),
          map_smul, LinearMap.smul_apply, smul_eq_mul]
      monotone' := by
        intro u v huv
        have hnonneg : ∀ x, 0 ≤ (v - u) x := fun x => sub_nonneg.mpr (huv x)
        have hB0 : 0 ≤ B (v - u) (chi (v - u)) := hpos (v - u) (chi (v - u)) hnonneg (fun x => (hchi_01 _ x).1)
        have hK : IsCompact (tsupport u ∪ tsupport v) := u.hasCompactSupport.union v.hasCompactSupport
        obtain ⟨ψ, V, hV_open, hsub, h1, _, _⟩ := exists_bump_in_open hK isOpen_univ (subset_univ _)
        have hsub_u : tsupport u ⊆ V := subset_union_left.trans hsub
        have hsub_v : tsupport v ⊆ V := subset_union_right.trans hsub
        have hsub_vu : tsupport (v - u) ⊆ V := by
          have h1' : tsupport (v - u) ⊆ tsupport v ∪ tsupport u := by
            refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
            intro x hx
            rw [Function.mem_support] at hx
            by_contra hnot
            simp only [mem_union, not_or] at hnot
            have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hnot.1
            have hu0 : u x = 0 := image_eq_zero_of_notMem_tsupport hnot.2
            exact hx (by simp [hv0, hu0])
          exact h1'.trans (by rw [union_comm]; exact hsub)
        have hsub_eq : Λfun (v - u) = Λfun v - Λfun u := by
          rw [hΛ_eq (v - u) ψ V hV_open hsub_vu h1, hΛ_eq v ψ V hV_open hsub_v h1,
            hΛ_eq u ψ V hV_open hsub_u h1, map_sub, LinearMap.sub_apply]
        linarith [hB0, hsub_eq] }
  have hΛ_nonneg : ∀ w : C_c(X, ℝ), (∀ x, 0 ≤ w x) → 0 ≤ Λ w := by
    intro w hw
    have h0 : (0 : C_c(X, ℝ)) ≤ w := hw
    have := Λ.monotone' h0
    simpa [map_zero] using this
  have hB_eq_nonneg : ∀ u v : C_c(X, ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → B u v = Λ (u * v) := by
    intro u v hu hv
    have hdiff_le : ∀ ε : ℝ, 0 < ε → |B u v - Λ (u * v)| ≤ 2 * ε * Λ u := by
      intro ε hε
      let U : X → Set X := fun x => {y : X | |v y - v x| < ε}
      have hU_open : ∀ x, IsOpen (U x) := fun x =>
        isOpen_lt (v.continuous.sub continuous_const).abs continuous_const
      have hloc : ∀ x ∈ tsupport u, ∃ (gx : C_c(X, ℝ)) (Vx : Set X),
          IsOpen Vx ∧ x ∈ Vx ∧ (∀ y ∈ Vx, gx y = 1) ∧ tsupport gx ⊆ U x ∧ ∀ y, 0 ≤ gx y ∧ gx y ≤ 1 := by
        intro x _
        obtain ⟨gx, Vx, hVx_open, hxVx, hgx1, hgx_sub, hgx01⟩ :=
          exists_bump_in_open (isCompact_singleton (x := x)) (hU_open x)
            (by intro y hy; rw [mem_singleton_iff.mp hy]; simp [U, hε])
        exact ⟨gx, Vx, hVx_open, hxVx (mem_singleton x), hgx1, hgx_sub, hgx01⟩
      choose gx Vx hVx_open hx_in hgx1 hgx_sub hgx01 using hloc
      have hcov : tsupport u ⊆ ⋃ x : tsupport u, Vx x.1 x.2 :=
        fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hx_in x hx⟩
      obtain ⟨s, hs⟩ := u.hasCompactSupport.elim_finite_subcover
        (fun x : tsupport u => Vx x.1 x.2) (fun x => hVx_open x.1 x.2) hcov
      let e := s.equivFin
      let m := s.card
      let pt : Fin m → X := fun i => (e.symm i).1.1
      let g : Fin m → C_c(X, ℝ) := fun i => gx (e.symm i).1.1 (e.symm i).1.2
      have hg01 : ∀ i y, 0 ≤ g i y ∧ g i y ≤ 1 := fun i y => hgx01 _ _ y
      have hg_sub : ∀ i, tsupport (g i) ⊆ U (pt i) := fun i => hgx_sub _ _
      have hg_cov : ∀ y ∈ tsupport u, ∃ i : Fin m, g i y = 1 := by
        intro y hy
        have hmem := hs hy
        simp only [mem_iUnion, exists_prop] at hmem
        obtain ⟨x, hxs, hyx⟩ := hmem
        refine ⟨e ⟨x, hxs⟩, ?_⟩
        have heq : e.symm (e ⟨x, hxs⟩) = ⟨x, hxs⟩ := e.symm_apply_apply _
        dsimp only [g]
        rw [heq]
        exact hgx1 x.1 x.2 y hyx
      let rho : Fin m → C_c(X, ℝ) := fun i =>
        { toFun := fun y => (∏ j ∈ Finset.univ.filter (· < i), (1 - g j y)) * g i y
          continuous_toFun :=
            (continuous_finsetProd _ (fun j _ => continuous_const.sub (g j).continuous)).mul (g i).continuous
          hasCompactSupport' := by
            have hsub : Function.support (fun y => (∏ j ∈ Finset.univ.filter (· < i), (1 - g j y)) * g i y) ⊆
                tsupport (g i) := by
              intro y hy
              rw [Function.mem_support] at hy
              apply subset_closure
              rw [Function.mem_support]
              intro h0
              exact hy (by simp [h0])
            exact (g i).hasCompactSupport.of_isClosed_subset (isClosed_tsupport _)
              (closure_minimal hsub (isClosed_tsupport _)) }
      have hrho_nonneg : ∀ i y, 0 ≤ rho i y := by
        intro i y
        refine mul_nonneg (Finset.prod_nonneg (fun j _ => ?_)) (hg01 i y).1
        linarith [(hg01 j y).2]
      have hrho_tsupp : ∀ i, tsupport (rho i) ⊆ U (pt i) := by
        intro i
        have hsub : Function.support (rho i : X → ℝ) ⊆ tsupport (g i) := by
          intro y hy
          rw [Function.mem_support] at hy
          apply subset_closure
          rw [Function.mem_support]
          intro h0
          apply hy
          change (∏ j ∈ Finset.univ.filter (· < i), (1 - g j y)) * g i y = 0
          simp [h0]
        exact (closure_minimal hsub (isClosed_tsupport _)).trans (hg_sub i)
      have hsum_u : ∑ i : Fin m, rho i * u = u := by
        ext y
        simp only [CompactlySupportedContinuousMap.coe_sum, Finset.sum_apply,
          CompactlySupportedContinuousMap.coe_mul, Pi.mul_apply, ← Finset.sum_mul]
        by_cases hy : y ∈ tsupport u
        · obtain ⟨i₀, hi₀⟩ := hg_cov y hy
          have hsum1 : ∑ i : Fin m, rho i y = 1 := by
            have htel := telescoping_sum_eq_one m (fun i => g i y)
            have hprod0 : ∏ i : Fin m, (1 - g i y) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i₀) (by linarith)
            have h1 : ∑ i : Fin m, rho i y = 1 - ∏ i : Fin m, (1 - g i y) := htel
            linarith
          rw [hsum1, one_mul]
        · have hu0 : u y = 0 := image_eq_zero_of_notMem_tsupport hy
          simp [hu0]
      have hstep : ∀ i : Fin m, |B (rho i * u) v - Λ ((rho i * u) * v)| ≤ 2 * ε * Λ (rho i * u) := by
        intro i
        set ui : C_c(X, ℝ) := rho i * u
        set ci : ℝ := v (pt i)
        have hui_nonneg : ∀ y, 0 ≤ ui y := fun y => mul_nonneg (hrho_nonneg i y) (hu y)
        have hui_tsupp : tsupport ui ⊆ U (pt i) := by
          have hsub : Function.support (ui : X → ℝ) ⊆ tsupport (rho i) := by
            intro y hy
            rw [Function.mem_support] at hy
            apply subset_closure
            rw [Function.mem_support]
            intro h0
            exact hy (by simp [ui, h0])
          exact (closure_minimal hsub (isClosed_tsupport _)).trans (hrho_tsupp i)
        obtain ⟨η, W, hW_open, hW_sub, hη1, hη_tsupp, hη01⟩ :=
          exists_bump_in_open ui.hasCompactSupport (hU_open (pt i)) hui_tsupp
        have hB_eq_η : B ui v = B ui (η * v) := by
          have h0 : B ui (v - η * v) = 0 := by
            apply hdisj ui (v - η * v)
            refine tsupport_sub_disjoint_of_eq_on_open hW_open hW_sub ?_
            intro y hy
            simp [hη1 y hy]
          rw [map_sub] at h0
          linarith
        have hB_η : B ui η = Λ ui := (hΛ_eq ui η W hW_open hW_sub hη1).symm
        have hB_lo : (ci - ε) * Λ ui ≤ B ui v := by
          have hnn : ∀ y, 0 ≤ (η * v - (ci - ε) • η) y := by
            intro y
            simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply,
              CompactlySupportedContinuousMap.coe_mul, Pi.mul_apply,
              CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
            by_cases hy : y ∈ tsupport η
            · have hyU : |v y - ci| < ε := hη_tsupp hy
              have hv_lo : ci - ε ≤ v y := by linarith [(abs_lt.mp hyU).1]
              nlinarith [(hη01 y).1]
            · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
              simp [hη0]
          have h0 := hpos ui (η * v - (ci - ε) • η) hui_nonneg hnn
          rw [map_sub, map_smul, smul_eq_mul, hB_η, ← hB_eq_η] at h0
          linarith
        have hB_hi : B ui v ≤ (ci + ε) * Λ ui := by
          have hnn : ∀ y, 0 ≤ ((ci + ε) • η - η * v) y := by
            intro y
            simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply,
              CompactlySupportedContinuousMap.coe_mul, Pi.mul_apply,
              CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
            by_cases hy : y ∈ tsupport η
            · have hyU : |v y - ci| < ε := hη_tsupp hy
              have hv_hi : v y ≤ ci + ε := by linarith [(abs_lt.mp hyU).2]
              nlinarith [(hη01 y).1]
            · have hη0 : η y = 0 := image_eq_zero_of_notMem_tsupport hy
              simp [hη0]
          have h0 := hpos ui ((ci + ε) • η - η * v) hui_nonneg hnn
          rw [map_sub, map_smul, smul_eq_mul, hB_η, ← hB_eq_η] at h0
          linarith
        have hΛ_lo : (ci - ε) * Λ ui ≤ Λ (ui * v) := by
          have hnn : ∀ y, 0 ≤ (ui * v - (ci - ε) • ui) y := by
            intro y
            simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply,
              CompactlySupportedContinuousMap.coe_mul, Pi.mul_apply,
              CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
            by_cases hy : y ∈ tsupport ui
            · have hyU : |v y - ci| < ε := hui_tsupp hy
              have hv_lo : ci - ε ≤ v y := by linarith [(abs_lt.mp hyU).1]
              nlinarith [hui_nonneg y]
            · have hui0 : ui y = 0 := image_eq_zero_of_notMem_tsupport hy
              simp [hui0]
          have h0 := hΛ_nonneg (ui * v - (ci - ε) • ui) hnn
          rw [map_sub, map_smul, smul_eq_mul] at h0
          linarith
        have hΛ_hi : Λ (ui * v) ≤ (ci + ε) * Λ ui := by
          have hnn : ∀ y, 0 ≤ ((ci + ε) • ui - ui * v) y := by
            intro y
            simp only [CompactlySupportedContinuousMap.coe_sub, Pi.sub_apply,
              CompactlySupportedContinuousMap.coe_mul, Pi.mul_apply,
              CompactlySupportedContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
            by_cases hy : y ∈ tsupport ui
            · have hyU : |v y - ci| < ε := hui_tsupp hy
              have hv_hi : v y ≤ ci + ε := by linarith [(abs_lt.mp hyU).2]
              nlinarith [hui_nonneg y]
            · have hui0 : ui y = 0 := image_eq_zero_of_notMem_tsupport hy
              simp [hui0]
          have h0 := hΛ_nonneg ((ci + ε) • ui - ui * v) hnn
          rw [map_sub, map_smul, smul_eq_mul] at h0
          linarith
        rw [abs_le]
        constructor <;> linarith
      have hB_sum : B u v = ∑ i : Fin m, B (rho i * u) v := by
        conv_lhs => rw [← hsum_u]
        rw [map_sum, LinearMap.coe_sum, Finset.sum_apply]
      have hΛ_sum : Λ (u * v) = ∑ i : Fin m, Λ ((rho i * u) * v) := by
        conv_lhs => rw [← hsum_u]
        rw [Finset.sum_mul, map_sum]
      have hΛu_sum : Λ u = ∑ i : Fin m, Λ (rho i * u) := by
        conv_lhs => rw [← hsum_u]
        rw [map_sum]
      rw [hB_sum, hΛ_sum, ← Finset.sum_sub_distrib, hΛu_sum, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => hstep i))
    have hΛu_nn : 0 ≤ Λ u := hΛ_nonneg u hu
    have hzero : |B u v - Λ (u * v)| = 0 := by
      by_contra hne
      have hpos_d : 0 < |B u v - Λ (u * v)| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hne)
      set ε := |B u v - Λ (u * v)| / (4 * (Λ u + 1))
      have hε_pos : 0 < ε := div_pos hpos_d (by linarith)
      have hle := hdiff_le ε hε_pos
      have hlt : 2 * ε * Λ u < |B u v - Λ (u * v)| := by
        dsimp only [ε]
        have hd : 0 < 4 * (Λ u + 1) := by linarith
        rw [mul_div_assoc', div_mul_eq_mul_div, div_lt_iff₀ hd]
        nlinarith
      linarith
    exact sub_eq_zero.mp (abs_eq_zero.mp hzero)
  have hB_eq_all : ∀ u v : C_c(X, ℝ), B u v = Λ (u * v) := by
    intro u v
    rw [← posPart_sub_negPart u, ← posPart_sub_negPart v]
    simp only [map_sub, LinearMap.sub_apply, sub_mul, mul_sub,
      hB_eq_nonneg _ _ (posPart_nonneg u) (posPart_nonneg v),
      hB_eq_nonneg _ _ (posPart_nonneg u) (negPart_nonneg v),
      hB_eq_nonneg _ _ (negPart_nonneg u) (posPart_nonneg v),
      hB_eq_nonneg _ _ (negPart_nonneg u) (negPart_nonneg v)]
  refine ⟨RealRMK.rieszMeasure Λ, ?_, ?_⟩
  · unfold RealRMK.rieszMeasure
    infer_instance
  · intro u v
    rw [hB_eq_all u v, ← RealRMK.integral_rieszMeasure Λ (u * v)]
    rfl

end MainProof

theorem w_main : ∀ (N : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin N))), IsOpen Ω →
    ∀ B : C_c(Ω, ℝ) →ₗ[ℝ] C_c(Ω, ℝ) →ₗ[ℝ] ℝ,
      (∀ u v : C_c(Ω, ℝ), (∀ x, 0 ≤ u x) → (∀ x, 0 ≤ v x) → 0 ≤ B u v) →
      (∀ u v : C_c(Ω, ℝ), Disjoint (tsupport u) (tsupport v) → B u v = 0) →
      ∃ μ : Measure Ω, μ.Regular ∧ ∀ u v : C_c(Ω, ℝ), B u v = ∫ x, u x * v x ∂μ := by
  intro N Ω hΩ B hpos hdisj
  have : LocallyCompactSpace Ω := hΩ.locallyCompactSpace
  exact bilinear_eq_integral B hpos hdisj

end OMA_Proof_491817

theorem OMA.solution : type_of% @OMA.S_mo_491817.main := OMA_Proof_491817.w_main

