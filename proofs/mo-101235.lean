import OMAStatements.S_mo_101235

open CategoryTheory Limits Topology
open scoped Simplicial unitInterval

namespace OMA.M_mo_101235

private abbrev BInt := SingleObj (Multiplicative ℤ)

private lemma isConnected_BInt : IsConnected BInt where
  is_nonempty := ⟨SingleObj.star _⟩
  iso_constant F j := by
    refine ⟨NatIso.ofComponents
      (fun x => Discrete.eqToIso (congrArg (fun z => (F.obj z).as) (Subsingleton.elim x j)))
      (fun {x y} f => ?_)⟩
    subsingleton

private lemma hasPullbacks_BInt : HasPullbacks BInt := by
  have : ∀ {X Y Z : BInt} (f : X ⟶ Z) (g : Y ⟶ Z), HasLimit (cospan f g) := by
    intro X Y Z f g
    let cone : PullbackCone f g :=
      PullbackCone.mk (W := X) (𝟙 X) (f ≫ inv g) (by simp)
    exact ⟨⟨cone, PullbackCone.IsLimit.mk _ (fun s => s.fst)
      (fun s => Category.comp_id s.fst)
      (fun s => by
        change s.fst ≫ (f ≫ inv g) = s.snd
        rw [← Category.assoc, s.condition, Category.assoc, IsIso.hom_inv_id, Category.comp_id])
      (fun s m hm _ => by simpa [cone] using hm)⟩⟩
  exact hasPullbacks_of_hasLimit_cospan BInt

private def nerveCoord (n : ℕ) (c : (nerve BInt).obj (Opposite.op ⦋n⦌)) (i : Fin (n + 1)) : ℤ :=
  Multiplicative.toAdd (show Multiplicative ℤ from c.map (homOfLE (Fin.zero_le i)))

private lemma nerveCoord_whisker {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (c : (nerve BInt).obj (Opposite.op ⦋n⦌)) (i : Fin (m + 1)) :
    nerveCoord n c (g i) =
      nerveCoord m ((nerve BInt).map g.op c) i + nerveCoord n c (g 0) := by
  dsimp [nerveCoord]
  have hcomp : homOfLE (Fin.zero_le (g i)) =
      homOfLE (Fin.zero_le (g 0)) ≫ homOfLE (g.toOrderHom.monotone (Fin.zero_le i)) := rfl
  rw [hcomp, c.map_comp]
  rfl

private noncomputable def nerveSimplexToReal (n : ℕ)
    (c : (nerve BInt).obj (Opposite.op ⦋n⦌)) (t : stdSimplex ℝ (Fin (n + 1))) : ℝ :=
  ∑ i : Fin (n + 1), t i * (nerveCoord n c i : ℝ)

private lemma continuous_nerveSimplexToReal (n : ℕ)
    (c : (nerve BInt).obj (Opposite.op ⦋n⦌)) :
    Continuous (nerveSimplexToReal n c) :=
  continuous_finsetSum _ (fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).mul continuous_const)

private lemma nerveSimplexToReal_map {m n : ℕ} (g : ⦋m⦌ ⟶ ⦋n⦌)
    (c : (nerve BInt).obj (Opposite.op ⦋n⦌)) (t : stdSimplex ℝ (Fin (m + 1))) :
    nerveSimplexToReal n c (stdSimplex.map g t) =
      nerveSimplexToReal m ((nerve BInt).map g.op c) t + (nerveCoord n c (g 0) : ℝ) := by
  unfold nerveSimplexToReal
  calc ∑ j : Fin (n + 1), (stdSimplex.map g t) j * (nerveCoord n c j : ℝ)
      = ∑ j : Fin (n + 1), (∑ i ∈ Finset.univ.filter (fun i => g i = j), t i) *
          (nerveCoord n c j : ℝ) := by
        congr 1 with j
        simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
    _ = ∑ j : Fin (n + 1), ∑ i ∈ Finset.univ.filter (fun i => g i = j),
          t i * (nerveCoord n c (g i) : ℝ) := by
        congr 1 with j
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [(Finset.mem_filter.mp hi).2]
    _ = ∑ i : Fin (m + 1), t i * (nerveCoord n c (g i) : ℝ) := by
        exact Finset.sum_fiberwise Finset.univ g (fun i => t i * (nerveCoord n c (g i) : ℝ))
    _ = ∑ i : Fin (m + 1),
          (t i * (nerveCoord m ((nerve BInt).map g.op c) i : ℝ) +
            t i * (nerveCoord n c (g 0) : ℝ)) := by
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [nerveCoord_whisker, Int.cast_add, mul_add]
    _ = (∑ i : Fin (m + 1), t i * (nerveCoord m ((nerve BInt).map g.op c) i : ℝ)) +
          (∑ i : Fin (m + 1), t i) * (nerveCoord n c (g 0) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]
    _ = (∑ i : Fin (m + 1), t i * (nerveCoord m ((nerve BInt).map g.op c) i : ℝ)) +
          (nerveCoord n c (g 0) : ℝ) := by
        rw [stdSimplex.sum_eq_one, one_mul]

private noncomputable def nerveToCircleSSet :
    nerve BInt ⟶ TopCat.toSSet.obj (TopCat.of (AddCircle (1 : ℝ))) where
  app Δ := TypeCat.ofHom (fun c =>
    (TopCat.toSSetObjEquiv (TopCat.of (AddCircle (1 : ℝ))) Δ).symm
      ⟨fun t => (nerveSimplexToReal Δ.unop.len c t : AddCircle (1 : ℝ)),
        continuous_quotient_mk'.comp (continuous_nerveSimplexToReal Δ.unop.len c)⟩)
  naturality {Δ₁ Δ₂} f := by
    rcases Δ₁ with ⟨Δ₁⟩
    rcases Δ₂ with ⟨Δ₂⟩
    rcases f with ⟨g⟩
    ext c
    dsimp
    change _ = (TopCat.toSSet.obj (TopCat.of (AddCircle (1 : ℝ)))).map g.op
      ((TopCat.toSSetObjEquiv (TopCat.of (AddCircle (1 : ℝ))) (Opposite.op Δ₁)).symm _)
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    dsimp only [Opposite.unop_op]
    congr 1
    ext t
    dsimp
    rw [nerveSimplexToReal_map]
    change ((nerveSimplexToReal Δ₂.len ((nerve BInt).map g.op c) t : ℝ) : AddCircle (1 : ℝ)) =
      ((nerveSimplexToReal Δ₂.len ((nerve BInt).map g.op c) t +
        (nerveCoord Δ₁.len c (g 0) : ℝ) : ℝ) : AddCircle (1 : ℝ))
    refine QuotientAddGroup.eq.mpr ⟨nerveCoord Δ₁.len c (g 0), ?_⟩
    simp

end OMA.M_mo_101235

open OMA.M_mo_101235 in
theorem OMA.solution : type_of% @OMA.S_mo_101235.main := by
  refine ⟨BInt, inferInstance, isConnected_BInt, hasPullbacks_BInt, ?_⟩
  rintro ⟨_, htriv⟩
  let T : TopCat.{0} := TopCat.of (AddCircle (1 : ℝ))
  let p : |nerve BInt| ⟶ T := (sSetTopAdj.homEquiv (nerve BInt) T).symm nerveToCircleSSet
  let e₀ : (nerve BInt) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star _)
  let e₁ : (nerve BInt) _⦋1⦌ :=
    @ComposableArrows.mk₁ BInt _ (SingleObj.star _) (SingleObj.star _) (Multiplicative.ofAdd (1 : ℤ))
  let x₀ : |nerve BInt| := SSet.toTop.map (SSet.yonedaEquiv.symm e₀) default
  let γMap : TopCat.I.{0} ⟶ |nerve BInt| :=
    SSet.stdSimplex.toTopObjIsoI.inv ≫ SSet.toTop.map (SSet.yonedaEquiv.symm e₁)
  have hinv_eq : ∀ (k : Fin 2) (t : TopCat.I.{0}),
      (t = 0 ∧ k = 1 ∨ t = 1 ∧ k = 0) →
        SSet.stdSimplex.toTopObjIsoI.{0}.inv t =
          SSet.toTop.map (SSet.stdSimplex.δ k) default := by
    intro k t hkt
    apply (TopCat.mono_iff_injective (SSet.stdSimplex.toTopObjIsoI.{0}.hom)).mp inferInstance
    have hid := congrArg (fun m : TopCat.I.{0} ⟶ TopCat.I.{0} => m t)
      SSet.stdSimplex.toTopObjIsoI.{0}.inv_hom_id
    dsimp at hid
    rw [← hid]
    have hnat := SimplexCategory.toTopHomeo_naturality_apply.{0} (SimplexCategory.δ k) default
    rw [Subsingleton.elim (⦋0⦌.toTopHomeo default) (stdSimplex.vertex 0),
      stdSimplex.map_vertex] at hnat
    have hhom : SSet.stdSimplex.toTopObjIsoI.{0}.hom
        (SSet.toTop.map (SSet.stdSimplex.δ k) default) =
        TopCat.stdSimplexHomeomorphI.{0} (stdSimplex.vertex (SimplexCategory.δ k 0)) := by
      dsimp [SSet.stdSimplex.toTopObjIsoI]
      exact congrArg TopCat.stdSimplexHomeomorphI.{0} hnat
    rw [hhom]
    rcases hkt with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hval : (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) 0 = 0 := rfl
      rw [hval]
      simp
    · have hval : (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌) 0 = 1 := rfl
      rw [hval]
      simp
  have h0 : γMap 0 = x₀ := by
    have hδ1 : SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e₁ =
        SSet.yonedaEquiv.symm e₀ := by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      apply ComposableArrows.ext₀
      rfl
    dsimp [γMap]
    rw [hinv_eq 1 0 (Or.inl ⟨rfl, rfl⟩)]
    change (SSet.toTop.map (SSet.stdSimplex.δ (1 : Fin 2)) ≫
      SSet.toTop.map (SSet.yonedaEquiv.symm e₁)) default = x₀
    rw [← Functor.map_comp, hδ1]
  have h1 : γMap 1 = x₀ := by
    have hδ0 : SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e₁ =
        SSet.yonedaEquiv.symm e₀ := by
      rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm]
      congr 1
      apply ComposableArrows.ext₀
      rfl
    dsimp [γMap]
    rw [hinv_eq 0 1 (Or.inr ⟨rfl, rfl⟩)]
    change (SSet.toTop.map (SSet.stdSimplex.δ (0 : Fin 2)) ≫
      SSet.toTop.map (SSet.yonedaEquiv.symm e₁)) default = x₀
    rw [← Functor.map_comp, hδ0]
  let γ : Path x₀ x₀ :=
    { toFun := fun t => γMap ⟨t⟩
      continuous_toFun := γMap.hom.continuous.comp continuous_uliftUp
      source' := h0
      target' := h1 }
  have hpγ : ∀ t : I, p (γ t) = ((t : ℝ) : AddCircle (1 : ℝ)) := by
    intro t
    let s : stdSimplex ℝ (Fin 2) := TopCat.stdSimplexHomeomorphI.{0}.symm ⟨t⟩
    have hinv_s : SSet.stdSimplex.toTopObjIsoI.{0}.inv ⟨t⟩ =
        (SSet.toTopSimplex.{0}.inv.app ⦋1⦌) (ULift.up s) := by
      dsimp [s, SSet.stdSimplex.toTopObjIsoI, SimplexCategory.toTopHomeo]
      rfl
    have hadj : (sSetTopAdj.unit.app (nerve BInt) ≫ TopCat.toSSet.map p) = nerveToCircleSSet := by
      have hp_eq : sSetTopAdj.homEquiv (nerve BInt) T p = nerveToCircleSSet :=
        (sSetTopAdj.homEquiv (nerve BInt) T).right_inv nerveToCircleSSet
      rwa [sSetTopAdj.homEquiv_unit] at hp_eq
    have hpt : p (γ t) = (nerveSimplexToReal 1 e₁ s : AddCircle (1 : ℝ)) := by
      have h1' := congrArg (fun f : nerve BInt ⟶ TopCat.toSSet.obj T =>
        (TopCat.toSSetObjEquiv T (Opposite.op ⦋1⦌) (f.app (Opposite.op ⦋1⦌) e₁)) s) hadj
      have hrhs' : (TopCat.toSSetObjEquiv T (Opposite.op ⦋1⦌)
          (nerveToCircleSSet.app (Opposite.op ⦋1⦌) e₁)) s =
          (nerveSimplexToReal 1 e₁ s : AddCircle (1 : ℝ)) := by
        dsimp [nerveToCircleSSet]
        rw [Equiv.apply_symm_apply]
        rfl
      rw [hrhs'] at h1'
      rw [← h1']
      change p (SSet.toTop.map (SSet.yonedaEquiv.symm e₁) (SSet.stdSimplex.toTopObjIsoI.{0}.inv ⟨t⟩)) = _
      rw [hinv_s]
      have hu := sSetTopAdj_unit_app_app_down (nerve BInt) (Opposite.op ⦋1⦌) e₁
      have hu' := congrArg (fun g : SimplexCategory.toTop.{0}.obj ⦋1⦌ ⟶ |nerve BInt| =>
        p (g (ULift.up s))) hu
      exact hu'.symm
    rw [hpt]
    have hL : nerveSimplexToReal 1 e₁ s = (t : ℝ) := by
      unfold nerveSimplexToReal nerveCoord
      rw [Fin.sum_univ_two]
      have hc0 : Multiplicative.toAdd
          (show Multiplicative ℤ from e₁.map (homOfLE (Fin.zero_le 0))) = 0 := by
        have hid0 : (homOfLE (Fin.zero_le (0 : Fin 2)) : (0 : Fin 2) ⟶ 0) = 𝟙 0 := rfl
        rw [hid0, e₁.map_id]
        rfl
      have hc1 : Multiplicative.toAdd
          (show Multiplicative ℤ from e₁.map (homOfLE (Fin.zero_le 1))) = 1 := rfl
      rw [hc0, hc1]
      have hs1 : s 1 = (t : ℝ) := by
        dsimp [s, TopCat.stdSimplexHomeomorphI]
        rfl
      simp [hs1]
    rw [hL]
  have hsub1 : Subsingleton (FundamentalGroup |nerve BInt| x₀) :=
    (HomotopyGroup.pi1MulEquivFundamentalGroup (X := |nerve BInt|) (x := x₀)).symm.subsingleton
  have hhomot : γ.Homotopic (Path.refl x₀) := by
    have hq : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (Path.refl x₀) :=
      @Subsingleton.elim (FundamentalGroup |nerve BInt| x₀) hsub1 _ _
    exact Path.Homotopic.Quotient.eq.mp hq
  have hhomotT : (γ.map p.hom.continuous).toContinuousMap.HomotopicRel
      ((Path.refl x₀).map p.hom.continuous).toContinuousMap {0, 1} :=
    hhomot.map p.hom
  have hcov := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hzero_eq : (γ.map p.hom.continuous) 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    change p (γ 0) = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [hpγ 0]
    rfl
  have hzero_refl : ((Path.refl x₀).map p.hom.continuous) 0 = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    change p x₀ = ((0 : ℝ) : AddCircle (1 : ℝ))
    rw [← h0]
    exact hzero_eq
  have heq_end := hcov.liftPath_apply_one_eq_of_homotopicRel hhomotT (0 : ℝ) hzero_eq hzero_refl
  have hlhs : hcov.liftPath (γ.map p.hom.continuous).toContinuousMap (0 : ℝ) hzero_eq 1 = (1 : ℝ) := by
    have h := (hcov.eq_liftPath_iff hzero_eq (Γ := fun t : I => (t : ℝ))).mpr
      ⟨continuous_subtype_val, by ext t; exact (hpγ t).symm, rfl⟩
    exact congr_fun h.symm 1
  have hrhs : hcov.liftPath ((Path.refl x₀).map p.hom.continuous).toContinuousMap (0 : ℝ)
      hzero_refl 1 = (0 : ℝ) := by
    have h := (hcov.eq_liftPath_iff hzero_refl (Γ := fun _ : I => (0 : ℝ))).mpr
      ⟨continuous_const, by ext t; exact hzero_refl.symm, rfl⟩
    exact congr_fun h.symm 1
  rw [hlhs, hrhs] at heq_end
  norm_num at heq_end
