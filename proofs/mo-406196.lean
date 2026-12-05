import OMAStatements.S_mo_406196

namespace OMA.P_mo_406196

open scoped MatrixGroups UpperHalfPlane Topology ComplexConjugate Pointwise
open OMA.S_mo_406196

/-! ### Part 2: Orbifold fundamental group of `Γ ⋉ ℍ` -/

section OrbifoldPi1

variable (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]

/-- Extract the product of group elements along a `𝒢`-path in the action groupoid `Γ ⋉ ℍ`. -/
private def gpathToGroup :
    ∀ {x y : ℍ}, GPath (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid x y → Γ
  | _, _, .path _ => 1
  | _, _, .arrow g _ _ => g.1
  | _, _, .comp p q => gpathToGroup q * gpathToGroup p

private lemma gpathToGroup_rel {x y : ℍ}
    {p q : GPath (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid x y}
    (h : GPathRel (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid p q) :
    gpathToGroup Γ p = gpathToGroup Γ q := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | comp_congr _ _ ih₁ ih₂ => simp [gpathToGroup, ih₁, ih₂]
  | comp_assoc _ _ _ => simp [gpathToGroup, mul_assoc]
  | path_refl_comp _ => simp [gpathToGroup]
  | comp_path_refl _ => simp [gpathToGroup]
  | arrow_id _ => rfl
  | arrow_comp _ _ _ _ _ _ => rfl
  | path_trans _ _ => simp [gpathToGroup]
  | path_homotopic _ => rfl
  | @slide γ _ _ _ _ _ _ _ _ =>
    simp only [gpathToGroup, one_mul, mul_one]
    have hcont : Continuous (fun t : unitInterval ↦ (γ t).1) :=
      continuous_fst.comp γ.continuous
    have hlc : IsLocallyConstant (fun t : unitInterval ↦ (γ t).1) :=
      (IsLocallyConstant.iff_continuous _).mpr hcont
    exact hlc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 0) (Set.mem_univ 1)

/-- Every `𝒢`-path in `Γ ⋉ ℍ` is equivalent to a single group arrow followed by a path in `ℍ`. -/
private lemma gpath_normal_form {x y : ℍ}
    (p : GPath (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid x y) :
    ∃ c : Path (gpathToGroup Γ p • x) y,
      GPathRel (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid p
        ((GPath.arrow (𝒢 := (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid)
          (gpathToGroup Γ p, x) rfl rfl).comp (GPath.path c)) := by
  let 𝒢 := (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid
  induction p with
  | @path x y c =>
    refine ⟨c.cast (one_smul Γ x) rfl, ?_⟩
    have h1 : GPathRel 𝒢
        (GPath.arrow (𝒢 := 𝒢) (((1 : Γ), x) : 𝒢.Mor) rfl (one_smul Γ x))
        (GPath.path (Path.refl x)) :=
      GPathRel.arrow_id x
    have haux : ∀ (x' : ℍ) (hx' : x' = x) (h1' : 𝒢.tgt (((1 : Γ), x) : 𝒢.Mor) = x'),
        ((GPath.arrow (𝒢 := 𝒢) (((1 : Γ), x) : 𝒢.Mor) rfl h1').comp
          (GPath.path (c.cast hx' rfl))) =
        ((GPath.arrow (𝒢 := 𝒢) (((1 : Γ), x) : 𝒢.Mor) rfl (one_smul Γ x)).comp
          (GPath.path c)) := by
      rintro _ rfl _; congr 1
    have heq := haux ((1 : Γ) • x) (one_smul Γ x) rfl
    exact heq.symm ▸
      (GPathRel.path_refl_comp (.path c)).symm.trans (GPathRel.comp_congr h1.symm (.refl _))
  | @arrow x y g hs ht =>
    rcases g with ⟨γ, z⟩
    dsimp [hyperbolicOrbifoldGroupoid] at hs ht
    subst hs
    refine ⟨(Path.refl y).cast ht rfl, ?_⟩
    have heq : (GPath.arrow (𝒢 := 𝒢) ((γ, z) : 𝒢.Mor) rfl rfl).comp
          (GPath.path ((Path.refl y).cast ht rfl)) =
        (GPath.arrow (𝒢 := 𝒢) ((γ, z) : 𝒢.Mor) rfl ht).comp (GPath.path (Path.refl y)) := by
      subst ht
      congr 1
    exact heq.symm ▸ (GPathRel.comp_path_refl _).symm
  | @comp x y z p₁ p₂ ih₁ ih₂ =>
    let g₁ := gpathToGroup Γ p₁
    let g₂ := gpathToGroup Γ p₂
    obtain ⟨c₁, hc₁⟩ := ih₁
    obtain ⟨c₂, hc₂⟩ := ih₂
    let γ_slide : C(unitInterval, 𝒢.Mor) :=
      ⟨fun t ↦ ((g₂, c₁ t) : Γ × ℍ), continuous_const.prodMk c₁.continuous⟩
    have hs0 : 𝒢.src (γ_slide 0) = g₁ • x := c₁.source
    have hs1 : 𝒢.src (γ_slide 1) = y := c₁.target
    have ht0 : 𝒢.tgt (γ_slide 0) = (g₂ * g₁) • x := by
      change g₂ • c₁ 0 = (g₂ * g₁) • x
      rw [c₁.source, mul_smul]
    have ht1 : 𝒢.tgt (γ_slide 1) = g₂ • y := by
      change g₂ • c₁ 1 = g₂ • y
      rw [c₁.target]
    have hslide := GPathRel.slide (𝒢 := 𝒢)
      γ_slide (x₀ := g₁ • x) (x₁ := y) (y₀ := (g₂ * g₁) • x) (y₁ := g₂ • y)
      hs0 hs1 ht0 ht1
    let c₁' : Path ((g₂ * g₁) • x) (g₂ • y) :=
      ⟨⟨fun t ↦ g₂ • c₁ t, (continuous_const_smul g₂).comp c₁.continuous⟩,
        by simp [g₁, mul_smul, c₁.source], by simp [c₁.target]⟩
    refine ⟨c₁'.trans c₂, ?_⟩
    have hstep1 : GPathRel 𝒢 (p₁.comp p₂)
        (((GPath.arrow (𝒢 := 𝒢) ((g₁, x) : 𝒢.Mor) rfl rfl).comp (GPath.path c₁)).comp
          ((GPath.arrow (𝒢 := 𝒢) ((g₂, y) : 𝒢.Mor) rfl rfl).comp (GPath.path c₂))) :=
      GPathRel.comp_congr hc₁ hc₂
    have hγ0 : γ_slide 0 = ((g₂, g₁ • x) : 𝒢.Mor) := Prod.ext rfl c₁.source
    have hγ1 : γ_slide 1 = ((g₂, y) : 𝒢.Mor) := Prod.ext rfl c₁.target
    have harrow_eq : ∀ {u v : ℍ} (a b : 𝒢.Mor) (hab : a = b) h1 h2 h3 h4,
        GPath.arrow (𝒢 := 𝒢) (x := u) (y := v) a h1 h2 =
        GPath.arrow (𝒢 := 𝒢) (x := u) (y := v) b h3 h4 := by
      rintro _ _ _ _ rfl _ _ _ _; rfl
    have ha0 := harrow_eq _ _ hγ0 hs0 ht0 rfl (mul_smul g₂ g₁ x).symm
    have ha1 := harrow_eq _ _ hγ1 hs1 ht1 rfl rfl
    have hp_src : (⟨⟨fun t ↦ 𝒢.src (γ_slide t),
        𝒢.continuous_src.comp γ_slide.continuous⟩,
        hs0, hs1⟩ : Path (g₁ • x) y) = c₁ := by
      ext t; rfl
    have hp_tgt : (⟨⟨fun t ↦ 𝒢.tgt (γ_slide t),
        𝒢.continuous_tgt.comp γ_slide.continuous⟩,
        ht0, ht1⟩ : Path ((g₂ * g₁) • x) (g₂ • y)) = c₁' := by
      ext t; rfl
    have hslide' : GPathRel 𝒢
        ((GPath.path c₁).comp (GPath.arrow (𝒢 := 𝒢) ((g₂, y) : 𝒢.Mor) rfl rfl))
        ((GPath.arrow (𝒢 := 𝒢) ((g₂, g₁ • x) : 𝒢.Mor) rfl (mul_smul g₂ g₁ x).symm).comp
          (GPath.path c₁')) := by
      have hs := hslide.symm
      rw [ha0, ha1, hp_src, hp_tgt] at hs
      exact hs
    have harrow_mul : GPathRel 𝒢
        ((GPath.arrow (𝒢 := 𝒢) ((g₁, x) : 𝒢.Mor) rfl rfl).comp
          (GPath.arrow (𝒢 := 𝒢) ((g₂, g₁ • x) : 𝒢.Mor) rfl (mul_smul g₂ g₁ x).symm))
        (GPath.arrow (𝒢 := 𝒢) ((g₂ * g₁, x) : 𝒢.Mor) rfl rfl) :=
      GPathRel.arrow_comp (𝒢 := 𝒢)
        ((g₁, x) : 𝒢.Mor) ((g₂, g₁ • x) : 𝒢.Mor) rfl rfl rfl (mul_smul g₂ g₁ x).symm
    refine hstep1.trans ?_
    refine (GPathRel.comp_assoc _ _ _).trans ?_
    refine (GPathRel.comp_congr (.refl _) (GPathRel.comp_assoc _ _ _).symm).trans ?_
    refine (GPathRel.comp_congr (.refl _) (GPathRel.comp_congr hslide' (.refl _))).trans ?_
    refine (GPathRel.comp_congr (.refl _) (GPathRel.comp_assoc _ _ _)).trans ?_
    refine (GPathRel.comp_assoc _ _ _).symm.trans ?_
    exact GPathRel.comp_congr harrow_mul (GPathRel.path_trans c₁' c₂)

private def mulOpInvEquiv (G : Type*) [Group G] : Gᵐᵒᵖ ≃* G where
  toFun x := x.unop⁻¹
  invFun g := MulOpposite.op g⁻¹
  left_inv x := by simp
  right_inv g := by simp
  map_mul' x y := by simp [mul_inv_rev]

private noncomputable def orbifoldPi1Equiv (z : ℍ) :
    OrbifoldFundamentalGroup (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid z ≃* Γ := by
  let θ : OrbifoldFundamentalGroup (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid z →* Γᵐᵒᵖ :=
    { toFun := Quot.lift (fun p ↦ MulOpposite.op (gpathToGroup Γ p))
        (fun _ _ h ↦ congrArg MulOpposite.op (gpathToGroup_rel Γ h))
      map_one' := rfl
      map_mul' := fun a b ↦ by
        induction a using Quot.ind with | _ a =>
        induction b using Quot.ind with | _ b =>
        rfl }
  have hbij : Function.Bijective θ := by
    constructor
    · intro a b hab
      induction a using Quot.ind with | _ a =>
      induction b using Quot.ind with | _ b =>
      have hg : gpathToGroup Γ a = gpathToGroup Γ b := MulOpposite.op_injective hab
      obtain ⟨ca, hca⟩ := gpath_normal_form Γ a
      obtain ⟨cb, hcb⟩ := gpath_normal_form Γ b
      apply Quot.sound
      revert ca hca
      rw [hg]
      intro ca hca
      refine hca.trans (GPathRel.trans ?_ hcb.symm)
      exact GPathRel.comp_congr (.refl _) (.path_homotopic (SimplyConnectedSpace.paths_homotopic _ _))
    · intro g
      let c : Path (g.unop • z) z := PathConnectedSpace.somePath (g.unop • z) z
      refine ⟨Quot.mk _ ((GPath.arrow (𝒢 := (hyperbolicOrbifoldGroupoid Γ).toTopologicalGroupoid)
        (g.unop, z) rfl rfl).comp (GPath.path c)), ?_⟩
      change MulOpposite.op (1 * g.unop) = g
      simp
  exact (MulEquiv.ofBijective θ hbij).trans (mulOpInvEquiv Γ)

end OrbifoldPi1

/-! ### Part 1: Topological fundamental group of `ℍ / Γ` -/

section ActionProperties

private lemma psl_mk_smul (g : SL(2, ℝ)) (z : ℍ) :
    (QuotientGroup.mk g : PSL(2, ℝ)) • z = g • z := by
  change (Matrix.SpecialLinearGroup.toGL g) • z = (Matrix.SpecialLinearGroup.mapGL ℝ g) • z
  congr 1

private lemma psl_faithful : FaithfulSMul PSL(2, ℝ) ℍ :=
  ⟨fun h ↦ Matrix.ProjectiveSpecialLinearGroup.toPGL_injective (eq_of_smul_eq_smul h)⟩

private lemma psl_pretransitive : MulAction.IsPretransitive PSL(2, ℝ) ℍ :=
  MulAction.IsPretransitive.of_smul_eq (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ))
    (fun {g z} ↦ psl_mk_smul g z)

private lemma psl_properSMul : ProperSMul PSL(2, ℝ) ℍ := by
  have := psl_pretransitive
  refine MulAction.properSMul_of_proper_orbitMap (x := UpperHalfPlane.I) ?_
  refine isProperMap_of_comp_of_surj (f := (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)))
    (g := fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I)
    QuotientGroup.continuous_mk (continuous_smul.comp (continuous_id.prodMk continuous_const)) ?_
    QuotientGroup.mk_surjective
  have hcomp : (fun g : PSL(2, ℝ) ↦ g • UpperHalfPlane.I) ∘
      (QuotientGroup.mk : SL(2, ℝ) → PSL(2, ℝ)) = fun g : SL(2, ℝ) ↦ g • UpperHalfPlane.I := by
    funext g; exact psl_mk_smul g UpperHalfPlane.I
  rw [hcomp]
  exact UpperHalfPlane.isProperMap_smul_I

private lemma psl_t2 : T2Space PSL(2, ℝ) := by
  have hclosed : IsClosed (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) := by
    have : (Subgroup.center SL(2, ℝ) : Set SL(2, ℝ)) =
        ⋂ g : SL(2, ℝ), {x : SL(2, ℝ) | g * x = x * g} := by
      ext x; simp [Subgroup.mem_center_iff]
    rw [this]
    exact isClosed_iInter fun g ↦ isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  exact QuotientGroup.instT2Space

private lemma gamma_properSMul (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    ProperSMul Γ ℍ := by
  have := psl_properSMul
  have := psl_t2
  have : IsClosed (Γ : Set PSL(2, ℝ)) := Subgroup.isClosed_of_discrete
  infer_instance

private lemma gamma_properlyDiscontinuous (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    ProperlyDiscontinuousSMul Γ ℍ := by
  have := gamma_properSMul Γ
  exact properlyDiscontinuousSMul_iff_properSMul.mpr inferInstance

private lemma gamma_faithful (Γ : Subgroup PSL(2, ℝ)) : FaithfulSMul Γ ℍ := by
  have := psl_faithful
  exact ⟨fun h ↦ Subtype.ext (eq_of_smul_eq_smul h)⟩

private lemma quotient_t2 (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    T2Space (MulAction.orbitRel.Quotient Γ ℍ) := by
  have := gamma_properSMul Γ
  exact t2Space_quotient_mulAction_of_properSMul

private lemma quotient_compact (Γ : Subgroup PSL(2, ℝ)) [CompactSpace (PSL(2, ℝ) ⧸ Γ)] :
    CompactSpace (MulAction.orbitRel.Quotient Γ ℍ) := by
  let f : PSL(2, ℝ) ⧸ Γ → MulAction.orbitRel.Quotient Γ ℍ :=
    Quotient.lift (fun g : PSL(2, ℝ) ↦ Quotient.mk (MulAction.orbitRel Γ ℍ) (g⁻¹ • UpperHalfPlane.I))
      (fun a b hab ↦ by
        change QuotientGroup.leftRel Γ a b at hab
        rw [QuotientGroup.leftRel_apply] at hab
        apply Quotient.sound
        refine ⟨⟨a⁻¹ * b, hab⟩, ?_⟩
        change (a⁻¹ * b) • (b⁻¹ • UpperHalfPlane.I) = a⁻¹ • UpperHalfPlane.I
        rw [← mul_smul, mul_assoc, mul_inv_cancel, mul_one])
  have hf_cont : Continuous f := by
    refine continuous_quot_lift _ ?_
    exact continuous_quot_mk.comp (continuous_smul.comp (continuous_inv.prodMk continuous_const))
  have hf_surj : Function.Surjective f := by
    intro x
    induction x using Quotient.ind with | _ z =>
    have := psl_pretransitive
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq PSL(2, ℝ) UpperHalfPlane.I z
    refine ⟨QuotientGroup.mk g⁻¹, ?_⟩
    change Quotient.mk _ ((g⁻¹)⁻¹ • UpperHalfPlane.I) = Quotient.mk _ z
    rw [inv_inv, hg]
  rw [← isCompact_univ_iff, ← Set.range_eq_univ.mpr hf_surj]
  exact isCompact_range hf_cont

end ActionProperties

section TorsionFixedPoints

private lemma sl2_mem_center_iff (A : SL(2, ℝ)) :
    A ∈ Subgroup.center SL(2, ℝ) ↔ A = 1 ∨ A = -1 := by
  constructor
  · intro hA
    rw [← Matrix.SpecialLinearGroup.toGL_mem_center_iff,
      Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at hA
    obtain ⟨u, hu⟩ := hA
    have hval : A.1 = Matrix.scalar (Fin 2) (u : ℝ) := by
      simpa using hu.symm
    have hdet : (u : ℝ) ^ 2 = 1 := by
      have h1 := A.2
      rw [hval] at h1
      simpa [Matrix.det_fin_two, Matrix.scalar_apply] using h1
    rcases sq_eq_one_iff.mp hdet with hu1 | hum1
    · left; ext i j; rw [hval, hu1]; simp [Matrix.scalar_apply]
    · right; ext i j; rw [hval, hum1]
      simp only [Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.SpecialLinearGroup.coe_neg,
        Matrix.neg_apply, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · rw [Subgroup.mem_center_iff]; intro g; simp

private lemma sl2_pow_trace_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : M.det = 1) (htr : M.trace = 2) :
    ∀ k : ℕ, M ^ k = 1 + (k : ℝ) • (M - 1) := by
  have hsq : (M - 1) * (M - 1) = 0 := by
    rw [Matrix.det_fin_two] at hdet
    rw [Matrix.trace_fin_two] at htr
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination M 0 0 * htr - hdet
    · linear_combination M 0 1 * htr
    · linear_combination M 1 0 * htr
    · linear_combination M 1 1 * htr - hdet
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih]
    have hM : M = 1 + (M - 1) := by abel
    calc (1 + (k : ℝ) • (M - 1)) * M
        = (1 + (k : ℝ) • (M - 1)) * (1 + (M - 1)) := by congr 1
      _ = 1 + (M - 1) + (k : ℝ) • (M - 1) + (k : ℝ) • ((M - 1) * (M - 1)) := by
          rw [add_mul, mul_add, mul_add, one_mul, one_mul, smul_mul_assoc, mul_one,
            smul_mul_assoc]
          abel
      _ = 1 + ((k + 1 : ℕ) : ℝ) • (M - 1) := by
          rw [hsq, smul_zero, add_zero]
          push_cast
          rw [add_smul, one_smul]
          abel

private lemma sl2_isElliptic_of_pow_eq_one {A : SL(2, ℝ)}
    (hA1 : A ≠ 1) (hAm1 : A ≠ -1) {n : ℕ} (hn : 0 < n) (hpow : A ^ (2 * n) = 1) :
    (Matrix.SpecialLinearGroup.toGL A).IsElliptic := by
  change A.1.discr < 0
  rw [Matrix.discr_fin_two, A.2]
  by_contra hge
  push Not at hge
  set t : ℝ := A.1.trace
  have ht2 : 4 ≤ t ^ 2 := by linarith
  by_cases ht_eq2 : t = 2
  · have hk := sl2_pow_trace_two A.2 ht_eq2 (2 * n)
    have hA1' : A.1 ^ (2 * n) = 1 := by
      have := congrArg Subtype.val hpow
      simpa using this
    rw [hA1'] at hk
    have hzero : ((2 * n : ℕ) : ℝ) • (A.1 - 1) = 0 := by
      have := congrArg (fun X ↦ X - 1) hk.symm
      simpa using this
    have hne : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
    have hsub : A.1 - 1 = 0 := (smul_eq_zero.mp hzero).resolve_left hne
    exact hA1 (Subtype.ext (sub_eq_zero.mp hsub))
  · by_cases ht_eqm2 : t = -2
    · have htr_neg : (-A).1.trace = 2 := by
        change (-A.1).trace = 2
        rw [Matrix.trace_neg]
        linarith
      have hdet_neg : (-A).1.det = 1 := (-A).2
      have hk := sl2_pow_trace_two hdet_neg htr_neg (2 * n)
      have hA1' : (-A).1 ^ (2 * n) = 1 := by
        change (-A.1) ^ (2 * n) = 1
        rw [pow_mul, neg_sq, ← pow_mul]
        have := congrArg Subtype.val hpow
        simpa using this
      rw [hA1'] at hk
      have hzero : ((2 * n : ℕ) : ℝ) • ((-A).1 - 1) = 0 := by
        have := congrArg (fun X ↦ X - 1) hk.symm
        simpa using this
      have hne : ((2 * n : ℕ) : ℝ) ≠ 0 := by positivity
      have hsub : (-A).1 - 1 = 0 := (smul_eq_zero.mp hzero).resolve_left hne
      have hnegA : -A = 1 := Subtype.ext (sub_eq_zero.mp hsub)
      exact hAm1 (by rw [← neg_neg A, hnegA])
    · have ht_gt : 4 < t ^ 2 := by
        rcases lt_or_eq_of_le ht2 with hlt | heq
        · exact hlt
        · have hfac : (t - 2) * (t + 2) = 0 := by linarith
          rcases mul_eq_zero.mp hfac with h | h
          · exact (ht_eq2 (by linarith)).elim
          · exact (ht_eqm2 (by linarith)).elim
      set r : ℝ := Real.sqrt (t ^ 2 - 4)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by linarith)
      have hr_sq : r ^ 2 = t ^ 2 - 4 := Real.sq_sqrt (by linarith)
      set lam : ℝ := if 0 ≤ t then (t + r) / 2 else (t - r) / 2
      have hlam_eq : lam ^ 2 - t * lam + 1 = 0 := by
        dsimp only [lam]
        split_ifs <;> nlinarith
      have hlam_abs : 1 < |lam| := by
        dsimp only [lam]
        split_ifs with h0
        · have ht2' : 2 < t := by nlinarith
          have : 1 < (t + r) / 2 := by linarith
          rwa [abs_of_pos (by linarith)]
        · push Not at h0
          have ht2' : t < -2 := by nlinarith
          have : (t - r) / 2 < -1 := by linarith
          rw [abs_of_neg (by linarith)]
          linarith
      have h2lam : 2 * lam ≠ t := by
        dsimp only [lam]
        split_ifs <;> linarith
      have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
        rw [← Matrix.det_fin_two]; exact A.2
      have htr' : A.1 0 0 + A.1 1 1 = t := (Matrix.trace_fin_two A.1).symm
      have heig : ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ Matrix.mulVec A.1 v = lam • v := by
        by_cases hb : A.1 0 1 ≠ 0 ∨ A.1 0 0 ≠ lam
        · refine ⟨![A.1 0 1, -(A.1 0 0 - lam)], ?_, ?_⟩
          · intro hv
            have h0 := congrFun hv 0
            have h1 := congrFun hv 1
            simp at h0 h1
            rcases hb with hb | ha
            · exact hb h0
            · exact ha (by linarith)
          · ext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
              linear_combination -hdet - hlam_eq + lam * htr'
        · push Not at hb
          refine ⟨![A.1 1 1 - lam, -A.1 1 0], ?_, ?_⟩
          · intro hv
            have h0 := congrFun hv 0
            simp at h0
            exact h2lam (by linarith)
          · ext i; fin_cases i
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hb.1, hb.2]
            · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      obtain ⟨v, hv_ne, hv_eig⟩ := heig
      let M : Matrix (Fin 2) (Fin 2) ℝ := A.1
      have hpow_eig : ∀ m : ℕ, (M ^ m).mulVec v = (lam ^ m) • v := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul,
            pow_succ', mul_comm]
      have hA1' : M ^ (2 * n) = 1 := by
        have := congrArg Subtype.val hpow
        simpa [M] using this
      have hv1 : (lam ^ (2 * n)) • v = v := by
        have := hpow_eig (2 * n)
        rw [hA1', Matrix.one_mulVec] at this
        exact this.symm
      obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := Function.ne_iff.mp hv_ne
      have hlam_pow : lam ^ (2 * n) = 1 := by
        have := congrFun hv1 i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact mul_right_cancel₀ hi (by simpa using this)
      have habs_pow : |lam| ^ (2 * n) = 1 := by
        rw [← abs_pow, hlam_pow, abs_one]
      have hgt1 : 1 < |lam| ^ (2 * n) := one_lt_pow₀ hlam_abs (by omega)
      linarith

private lemma gamma_isOfFinOrder_iff_exists_fixedPt (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (g : Γ) : IsOfFinOrder g ↔ ∃ z : ℍ, g • z = z := by
  have := gamma_properlyDiscontinuous Γ
  constructor
  · intro hg
    by_cases hg1 : g = 1
    · exact ⟨UpperHalfPlane.I, by simp [hg1]⟩
    · rcases QuotientGroup.mk_surjective g.1 with ⟨A, hA⟩
      have hAn1 : A ≠ 1 := by
        intro h
        apply hg1
        apply Subtype.ext
        rw [← hA, h]
        rfl
      have hAnm1 : A ≠ -1 := by
        intro h
        apply hg1
        apply Subtype.ext
        rw [← hA, h]
        change QuotientGroup.mk (-1 : SL(2, ℝ)) = 1
        rw [QuotientGroup.eq_one_iff]
        exact (sl2_mem_center_iff (-1)).mpr (Or.inr rfl)
      rw [isOfFinOrder_iff_pow_eq_one] at hg
      obtain ⟨n, hn, hgn⟩ := hg
      have hAn_center : A ^ n ∈ Subgroup.center SL(2, ℝ) := by
        rw [← QuotientGroup.eq_one_iff]
        have h1 : (QuotientGroup.mk (A ^ n) : PSL(2, ℝ)) = (g ^ n).1 := by
          rw [Subgroup.coe_pow, ← hA]
          exact map_pow (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) A n
        rw [h1, hgn]
        rfl
      have hA2n : A ^ (2 * n) = 1 := by
        rw [mul_comm, pow_mul]
        rcases (sl2_mem_center_iff (A ^ n)).mp hAn_center with h1 | hm1
        · rw [h1, one_pow]
        · rw [hm1]; ext i j; simp [sq]
      have hell := sl2_isElliptic_of_pow_eq_one hAn1 hAnm1 hn hA2n
      refine ⟨UpperHalfPlane.fixedPt (Matrix.SpecialLinearGroup.toGL A) hell, ?_⟩
      change g.1 • UpperHalfPlane.fixedPt (Matrix.SpecialLinearGroup.toGL A) hell = _
      rw [← hA, psl_mk_smul]
      have hpos : (0 : ℝ) < (Matrix.SpecialLinearGroup.toGL A).val.det := by
        simp [Matrix.SpecialLinearGroup.toGL]
      exact (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mpr rfl
  · rintro ⟨z, hz⟩
    have hfin : (MulAction.stabilizer Γ z : Set Γ).Finite := by
      have h1 := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
        (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
      refine h1.subset fun γ hγ ↦ ?_
      change γ • z = z at hγ
      exact ⟨z, ⟨z, rfl, hγ⟩, rfl⟩
    have : Finite (MulAction.stabilizer Γ z) := hfin.to_subtype
    have hord : IsOfFinOrder (⟨g, hz⟩ : MulAction.stabilizer Γ z) := isOfFinOrder_of_finite _
    rw [isOfFinOrder_iff_pow_eq_one] at hord ⊢
    obtain ⟨n, hn, hpow⟩ := hord
    exact ⟨n, hn, congrArg Subtype.val hpow⟩

private lemma gamma_fixedPt_unique (Γ : Subgroup PSL(2, ℝ)) {g : Γ} (hg : g ≠ 1)
    {z₁ z₂ : ℍ} (h₁ : g • z₁ = z₁) (h₂ : g • z₂ = z₂) : z₁ = z₂ := by
  rcases QuotientGroup.mk_surjective g.1 with ⟨A, hA⟩
  have hnc : Matrix.SpecialLinearGroup.toGL A ∉ Subgroup.center (GL (Fin 2) ℝ) := by
    rw [Matrix.SpecialLinearGroup.toGL_mem_center_iff]
    intro hc
    apply hg
    apply Subtype.ext
    rw [← hA]
    exact (QuotientGroup.eq_one_iff A).mpr hc
  have hpos : (0 : ℝ) < (Matrix.SpecialLinearGroup.toGL A).val.det := by
    simp [Matrix.SpecialLinearGroup.toGL]
  have h₁' : Matrix.SpecialLinearGroup.toGL A • z₁ = z₁ := by
    have : g.1 • z₁ = z₁ := h₁
    rwa [← hA, psl_mk_smul] at this
  have h₂' : Matrix.SpecialLinearGroup.toGL A • z₂ = z₂ := by
    have : g.1 • z₂ = z₂ := h₂
    rwa [← hA, psl_mk_smul] at this
  have hell := UpperHalfPlane.isElliptic_of_exists_smul_eq_self hpos hnc ⟨z₁, h₁'⟩
  have hz₁ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mp h₁'
  have hz₂ := (UpperHalfPlane.gl_smul_eq_self_iff_eq_fixedPt hpos hell).mp h₂'
  exact hz₁.trans hz₂.symm

private lemma exists_nhds_nonSingular_punctured (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (z : ℍ) : ∃ U : Set ℍ, IsOpen U ∧ z ∈ U ∧
      (∀ g : Γ, ((g • ·) '' U ∩ U).Nonempty → g • z = z) ∧
      (∀ w ∈ U, w ≠ z → MulAction.stabilizer Γ w = ⊥) := by
  have := gamma_properlyDiscontinuous Γ
  obtain ⟨U₀, hU₀_nhds, hU₀_disj⟩ :=
    ProperlyDiscontinuousSMul.exists_nhds_image_smul_eq_self Γ z
  obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_nhds_iff.mp hU₀_nhds
  refine ⟨U, hU_open, hzU, fun g hg ↦ hU₀_disj g (hg.mono (Set.inter_subset_inter
    (Set.image_mono hU_sub) hU_sub)), fun w hwU hwz ↦ ?_⟩
  rw [Subgroup.eq_bot_iff_forall]
  intro g hg
  by_contra hg1
  have hgz : g • z = z := hU₀_disj g ⟨w, ⟨w, hU_sub hwU, hg⟩, hU_sub hwU⟩
  exact hwz (gamma_fixedPt_unique Γ hg1 hg hgz)

private lemma exists_nonSingular_pt (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ] :
    ∃ z₀ : ℍ, MulAction.stabilizer Γ z₀ = ⊥ := by
  obtain ⟨U, hU_open, hIU, _, hU_stab⟩ := exists_nhds_nonSingular_punctured Γ UpperHalfPlane.I
  have hopen_c : IsOpen ((UpperHalfPlane.coe : ℍ → ℂ) '' U) :=
    UpperHalfPlane.isOpenEmbedding_coe.isOpenMap U hU_open
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen_c Complex.I ⟨UpperHalfPlane.I, hIU, rfl⟩
  let z₀ : ℍ := ⟨Complex.I + (ε / 2 : ℝ), by simp⟩
  have hz₀_ball : (z₀ : ℂ) ∈ Metric.ball Complex.I ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    simp [z₀, abs_of_pos hε]
    linarith
  obtain ⟨w, hwU, hw_eq⟩ := hball hz₀_ball
  have hwz₀ : w = z₀ := UpperHalfPlane.ext hw_eq
  subst hwz₀
  refine ⟨z₀, hU_stab z₀ hwU ?_⟩
  intro heq
  have := congrArg (fun u : ℍ ↦ (u : ℂ).re) heq
  simp [z₀] at this
  linarith

private lemma singularQuot_closed_and_finite (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (PSL(2, ℝ) ⧸ Γ)] :
    let p : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk _
    let singSet : Set (MulAction.orbitRel.Quotient Γ ℍ) :=
      p '' {z : ℍ | MulAction.stabilizer Γ z ≠ ⊥}
    IsClosed singSet ∧ singSet.Finite := by
  intro p singSet
  have := quotient_compact Γ
  have := quotient_t2 Γ
  have hopen_p : IsOpenMap p := MulAction.isOpenQuotientMap_quotientMk.isOpenMap
  have hstab_smul : ∀ (g : Γ) (z : ℍ),
      MulAction.stabilizer Γ (g • z) = ⊥ ↔ MulAction.stabilizer Γ z = ⊥ := by
    intro g z
    simp only [Subgroup.eq_bot_iff_forall, MulAction.mem_stabilizer_iff]
    constructor
    · intro h γ hγ
      have h1 := h (g * γ * g⁻¹) (by simp [mul_smul, hγ])
      have h2 : g * γ * g⁻¹ = 1 := h1
      calc γ = g⁻¹ * (g * γ * g⁻¹) * g := by group
        _ = g⁻¹ * 1 * g := by rw [h2]
        _ = 1 := by group
    · intro h γ hγ
      have h1 := h (g⁻¹ * γ * g) (by simp [mul_smul, hγ])
      calc γ = g * (g⁻¹ * γ * g) * g⁻¹ := by group
        _ = g * 1 * g⁻¹ := by rw [h1]
        _ = 1 := by group
  have hp_mem_S : ∀ z : ℍ, p z ∈ singSet ↔ MulAction.stabilizer Γ z ≠ ⊥ := by
    intro z
    constructor
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨g, hg⟩ := Quotient.exact hwz
      change g • z = w at hg
      rw [← hg] at hw
      exact fun h ↦ hw ((hstab_smul g z).mpr h)
    · intro hz
      exact ⟨z, hz, rfl⟩
  have hclosed : IsClosed singSet := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    induction x using Quotient.ind with | _ z =>
    obtain ⟨U, hU_open, hzU, _, hU_stab⟩ := exists_nhds_nonSingular_punctured Γ z
    refine ⟨p '' U, ?_, hopen_p U hU_open, ⟨z, hzU, rfl⟩⟩
    rintro _ ⟨w, hwU, rfl⟩ hwS
    rw [hp_mem_S] at hwS
    by_cases hwz : w = z
    · rw [hwz] at hwS; exact hx ((hp_mem_S z).mpr hwS)
    · exact hwS (hU_stab w hwU hwz)
  have hdisc : IsDiscrete singSet := by
    rw [isDiscrete_iff_forall_mem_exists_isOpen]
    intro x hx
    induction x using Quotient.ind with | _ z =>
    obtain ⟨U, hU_open, hzU, _, hU_stab⟩ := exists_nhds_nonSingular_punctured Γ z
    refine ⟨p '' U, hopen_p U hU_open, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨w, hwU, rfl⟩, hwS⟩
      rw [hp_mem_S] at hwS
      by_cases hwz : w = z
      · subst hwz; rfl
      · exact (hwS (hU_stab w hwU hwz)).elim
    · rintro rfl
      exact ⟨⟨z, hzU, rfl⟩, hx⟩
  exact ⟨hclosed, hclosed.isCompact.finite hdisc⟩

end TorsionFixedPoints

/-! ### Cayley transform and local disk charts on `ℍ / Γ` -/

section LocalDiskChart

private noncomputable def cayleyFun (z : ℍ) (u : ℍ) : ℂ :=
  ((u : ℂ) - (z : ℂ)) / ((u : ℂ) - conj (z : ℂ))

private lemma cayley_denom_ne_zero (z u : ℍ) : (u : ℂ) - conj (z : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at this
  linarith [u.2, z.2]

private lemma cayley_norm_lt_one (z u : ℍ) : ‖cayleyFun z u‖ < 1 := by
  rw [cayleyFun, norm_div]
  have hden_pos : 0 < ‖(u : ℂ) - conj (z : ℂ)‖ := norm_pos_iff.mpr (cayley_denom_ne_zero z u)
  rw [div_lt_one hden_pos, ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _),
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    sub_neg_eq_add]
  nlinarith [u.2, z.2]

private lemma cayley_sub_conj_ne_zero (z : ℍ) : (z : ℂ) - conj (z : ℂ) ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add, Complex.zero_im] at this
  linarith [z.2]

private noncomputable def cayleyInvFun (z : ℍ) (w : Metric.ball (0 : ℂ) 1) : ℍ :=
  ⟨((z : ℂ) - conj (z : ℂ) * w.1) / (1 - w.1), by
    have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    have h1w : (1 : ℂ) - w.1 ≠ 0 := by
      intro h
      have : w.1 = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hw_lt
      exact lt_irrefl _ hw_lt
    have hns_lt : Complex.normSq w.1 < 1 := by
      rw [Complex.normSq_eq_norm_sq]
      nlinarith [norm_nonneg w.1]
    have hns_pos : 0 < Complex.normSq (1 - w.1) := Complex.normSq_pos.mpr h1w
    have him : (((z : ℂ) - conj (z : ℂ) * w.1) / (1 - w.1)).im =
        (z : ℂ).im * (1 - Complex.normSq w.1) / Complex.normSq (1 - w.1) := by
      simp only [Complex.div_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im, Complex.normSq_apply]
      ring
    rw [him]
    exact div_pos (mul_pos z.2 (by linarith)) hns_pos⟩

private noncomputable def cayleyHomeo (z : ℍ) : ℍ ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun u := ⟨cayleyFun z u, mem_ball_zero_iff.mpr (cayley_norm_lt_one z u)⟩
  invFun w := cayleyInvFun z w
  left_inv u := by
    apply UpperHalfPlane.ext
    dsimp [cayleyInvFun, cayleyFun]
    have hden := cayley_denom_ne_zero z u
    have hzc := cayley_sub_conj_ne_zero z
    have h1 : (1 : ℂ) - ((u : ℂ) - (z : ℂ)) / ((u : ℂ) - conj (z : ℂ)) ≠ 0 := by
      rw [one_sub_div hden]
      have hnum : (u : ℂ) - conj (z : ℂ) - ((u : ℂ) - (z : ℂ)) = (z : ℂ) - conj (z : ℂ) := by ring
      rw [hnum]
      exact div_ne_zero hzc hden
    rw [div_eq_iff h1]
    apply mul_right_cancel₀ hden
    field_simp [hden]
    ring
  right_inv w := by
    apply Subtype.ext
    dsimp [cayleyInvFun, cayleyFun]
    have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    have h1w : (1 : ℂ) - w.1 ≠ 0 := by
      intro h; have : w.1 = 1 := (sub_eq_zero.mp h).symm
      rw [this, norm_one] at hw_lt; exact lt_irrefl _ hw_lt
    have hzc := cayley_sub_conj_ne_zero z
    have hden : ((z : ℂ) - conj (z : ℂ) * w.1) / (1 - w.1) - conj (z : ℂ) ≠ 0 := by
      rw [div_sub' h1w]
      have hnum : (z : ℂ) - conj (z : ℂ) * w.1 - (1 - w.1) * conj (z : ℂ) =
          (z : ℂ) - conj (z : ℂ) := by ring
      rw [hnum]
      exact div_ne_zero hzc h1w
    rw [div_eq_iff hden]
    apply mul_right_cancel₀ h1w
    field_simp [h1w]
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    unfold cayleyFun
    exact (UpperHalfPlane.continuous_coe.sub continuous_const).div
      (UpperHalfPlane.continuous_coe.sub continuous_const) (cayley_denom_ne_zero z)
  continuous_invFun := by
    refine continuous_induced_rng.mpr ?_
    change Continuous (fun w : Metric.ball (0 : ℂ) 1 ↦ ((z : ℂ) - conj (z : ℂ) * w.1) / (1 - w.1))
    refine (continuous_const.sub (continuous_const.mul continuous_subtype_val)).div
      (continuous_const.sub continuous_subtype_val) ?_
    intro w
    have hw_lt : ‖w.1‖ < 1 := mem_ball_zero_iff.mp w.2
    intro h
    have : w.1 = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hw_lt
    exact lt_irrefl _ hw_lt

private lemma cayley_self (z : ℍ) : (cayleyHomeo z z : ℂ) = 0 := by
  simp [cayleyHomeo, cayleyFun]

private lemma cayley_smul_stabilizer_clean (Γ : Subgroup PSL(2, ℝ)) (z : ℍ)
    (h : MulAction.stabilizer Γ z) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ u : ℍ, cayleyFun z (h.1 • u) = ζ * cayleyFun z u := by
  rcases QuotientGroup.mk_surjective h.1.1 with ⟨A, hA⟩
  have hAz : A • z = z := by
    have : h.1.1 • z = z := h.2
    rwa [← hA, psl_mk_smul] at this
  have hden_z : (A.1 1 0 : ℂ) * (z : ℂ) + (A.1 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z
  let ζ : ℂ := ((A.1 1 0 : ℂ) * conj (z : ℂ) + (A.1 1 1 : ℂ)) /
    ((A.1 1 0 : ℂ) * (z : ℂ) + (A.1 1 1 : ℂ))
  have hζ_norm : ‖ζ‖ = 1 := by
    have hnum : (A.1 1 0 : ℂ) * conj (z : ℂ) + (A.1 1 1 : ℂ) =
        conj ((A.1 1 0 : ℂ) * (z : ℂ) + (A.1 1 1 : ℂ)) := by simp
    rw [show ζ = conj ((A.1 1 0 : ℂ) * (z : ℂ) + (A.1 1 1 : ℂ)) /
      ((A.1 1 0 : ℂ) * (z : ℂ) + (A.1 1 1 : ℂ)) from by rw [← hnum]]
    rw [norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hden_z)]
  refine ⟨ζ, hζ_norm, fun u ↦ ?_⟩
  have hAu : h.1 • u = A • u := by
    change h.1.1 • u = A • u
    rw [← hA, psl_mk_smul]
  rw [hAu]
  have hden_u : (A.1 1 0 : ℂ) * (u : ℂ) + (A.1 1 1 : ℂ) ≠ 0 := by
    simpa [UpperHalfPlane.denom, Matrix.SpecialLinearGroup.mapGL] using
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) u
  have hfz : (A.1 0 0 : ℂ) * (z : ℂ) + (A.1 0 1 : ℂ) =
      (z : ℂ) * ((A.1 1 0 : ℂ) * (z : ℂ) + (A.1 1 1 : ℂ)) := by
    have := congrArg UpperHalfPlane.coe hAz
    rw [UpperHalfPlane.coe_specialLinearGroup_apply] at this
    simpa using (div_eq_iff hden_z).mp this
  have hfcz : (A.1 0 0 : ℂ) * conj (z : ℂ) + (A.1 0 1 : ℂ) =
      conj (z : ℂ) * ((A.1 1 0 : ℂ) * conj (z : ℂ) + (A.1 1 1 : ℂ)) := by
    have := congrArg conj hfz
    simpa using this
  have hdet : (A.1 0 0 : ℂ) * (A.1 1 1 : ℂ) - (A.1 0 1 : ℂ) * (A.1 1 0 : ℂ) = 1 := by
    have := A.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  have hcoe_u : ((A • u : ℍ) : ℂ) =
      ((A.1 0 0 : ℂ) * (u : ℂ) + (A.1 0 1 : ℂ)) / ((A.1 1 0 : ℂ) * (u : ℂ) + (A.1 1 1 : ℂ)) := by
    simpa using UpperHalfPlane.coe_specialLinearGroup_apply A u
  let a : ℂ := A.1 0 0
  let b : ℂ := A.1 0 1
  let c : ℂ := A.1 1 0
  let d : ℂ := A.1 1 1
  have hden_u' : c * (u : ℂ) + d ≠ 0 := hden_u
  have hden_z' : c * (z : ℂ) + d ≠ 0 := hden_z
  have hfz' : a * (z : ℂ) + b = (z : ℂ) * (c * (z : ℂ) + d) := hfz
  have hfcz' : a * conj (z : ℂ) + b = conj (z : ℂ) * (c * conj (z : ℂ) + d) := hfcz
  have hdet' : a * d - b * c = 1 := hdet
  have hcoe_u' : ((A • u : ℍ) : ℂ) = (a * (u : ℂ) + b) / (c * (u : ℂ) + d) := hcoe_u
  have hnum_sub : ((A • u : ℍ) : ℂ) - (z : ℂ) =
      ((u : ℂ) - (z : ℂ)) / ((c * (u : ℂ) + d) * (c * (z : ℂ) + d)) := by
    rw [hcoe_u', eq_div_iff (mul_ne_zero hden_u' hden_z'), sub_mul,
      div_mul_eq_mul_div, mul_left_comm (a * (u : ℂ) + b), mul_div_cancel_left₀ _ hden_u']
    linear_combination (c * (u : ℂ) + d) * hfz' + ((u : ℂ) - (z : ℂ)) * hdet'
  have hden_cz : c * conj (z : ℂ) + d ≠ 0 := by
    have hnum : c * conj (z : ℂ) + d = conj (c * (z : ℂ) + d) := by
      simp [c, d]
    rw [hnum]
    exact star_ne_zero.mpr hden_z'
  have hden_sub : ((A • u : ℍ) : ℂ) - conj (z : ℂ) =
      ((u : ℂ) - conj (z : ℂ)) / ((c * (u : ℂ) + d) * (c * conj (z : ℂ) + d)) := by
    rw [hcoe_u', eq_div_iff (mul_ne_zero hden_u' hden_cz), sub_mul,
      div_mul_eq_mul_div, mul_left_comm (a * (u : ℂ) + b), mul_div_cancel_left₀ _ hden_u']
    linear_combination (c * (u : ℂ) + d) * hfcz' + ((u : ℂ) - conj (z : ℂ)) * hdet'
  dsimp only [cayleyFun, ζ]
  rw [hnum_sub, hden_sub]
  have hden_u_z := cayley_denom_ne_zero z u
  change ((u : ℂ) - (z : ℂ)) / ((c * (u : ℂ) + d) * (c * (z : ℂ) + d)) /
      (((u : ℂ) - conj (z : ℂ)) / ((c * (u : ℂ) + d) * (c * conj (z : ℂ) + d))) =
    (c * conj (z : ℂ) + d) / (c * (z : ℂ) + d) * (((u : ℂ) - (z : ℂ)) / ((u : ℂ) - conj (z : ℂ)))
  rw [div_div_div_eq, mul_comm ((u : ℂ) - (z : ℂ)), mul_assoc (c * (u : ℂ) + d),
    mul_assoc (c * (u : ℂ) + d), mul_div_mul_left _ _ hden_u', div_mul_div_comm]

private lemma complex_pow_surj_ball {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r)
    (v : ℂ) (hv : ‖v‖ ≤ r ^ m) : ∃ w : ℂ, ‖w‖ ≤ r ∧ w ^ m = v := by
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [hr.le], by rw [hv0, zero_pow (by omega)]⟩
  · let w : ℂ := ((‖v‖ ^ ((m : ℝ)⁻¹) : ℝ) : ℂ) * Complex.exp ((Complex.arg v / m : ℝ) * Complex.I)
    have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    refine ⟨w, ?_, ?_⟩
    · dsimp only [w]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hnorm_pos.le _),
        Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖v‖ ^ ((m : ℝ)⁻¹) ≤ (r ^ m) ^ ((m : ℝ)⁻¹) :=
            Real.rpow_le_rpow hnorm_pos.le hv (inv_nonneg.mpr hm_pos.le)
        _ = (r ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) := by rw [Real.rpow_natCast]
        _ = r := by rw [← Real.rpow_mul hr.le, mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
    · dsimp only [w]
      rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
      have h1 : (‖v‖ ^ ((m : ℝ)⁻¹)) ^ m = ‖v‖ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hnorm_pos.le,
          inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
      have h2 : (m : ℂ) * ((Complex.arg v / m : ℝ) * Complex.I) = Complex.arg v * Complex.I := by
        push_cast
        have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hm_ne]
      rw [h1, h2]
      exact Complex.norm_mul_exp_arg_mul_I v

private lemma local_disk_chart (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    (z : ℍ) (Ω : Set (MulAction.orbitRel.Quotient Γ ℍ))
    (hΩ_open : IsOpen Ω) (hzΩ : Quotient.mk (MulAction.orbitRel Γ ℍ) z ∈ Ω) :
    ∃ (W : Set (MulAction.orbitRel.Quotient Γ ℍ)) (ρ : ℝ) (_hρ : 0 < ρ)
      (_hW_open : IsOpen W) (hzW : Quotient.mk (MulAction.orbitRel Γ ℍ) z ∈ W)
      (_hW_sub : W ⊆ Ω) (φ : W ≃ₜ Metric.ball (0 : ℂ) ρ),
      (φ ⟨Quotient.mk _ z, hzW⟩ : ℂ) = 0 := by
  have := gamma_properlyDiscontinuous Γ
  have := gamma_faithful Γ
  have := quotient_t2 Γ
  let p : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk _
  let H := MulAction.stabilizer Γ z
  have hH_fin : (H : Set Γ).Finite := by
    have h1 := ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := Γ)
      (isCompact_singleton (x := z)) (isCompact_singleton (x := z))
    refine h1.subset fun γ hγ ↦ ?_
    change γ • z = z at hγ
    exact ⟨z, ⟨z, rfl, hγ⟩, rfl⟩
  let : Fintype H := hH_fin.fintype
  let m : ℕ := Fintype.card H
  have hm_pos : 0 < m := Fintype.card_pos
  -- Build the injective rotation homomorphism H → ℂ
  choose ζ hζ_norm hζ_eq using cayley_smul_stabilizer_clean Γ z
  have hζ_ne : ∀ h : H, ζ h ≠ 0 := fun h heq ↦ by
    have := hζ_norm h; rw [heq, norm_zero] at this; norm_num at this
  have hζ_mul : ∀ h₁ h₂ : H, ζ (h₁ * h₂) = ζ h₁ * ζ h₂ := by
    intro h₁ h₂
    let u₀ : ℍ := (cayleyHomeo z).symm ⟨1 / 2, by norm_num [Metric.mem_ball]⟩
    have hu₀ : cayleyFun z u₀ = 1 / 2 := by
      have := congrArg Subtype.val ((cayleyHomeo z).apply_symm_apply ⟨1 / 2, by norm_num [Metric.mem_ball]⟩)
      exact this
    have h1 := hζ_eq (h₁ * h₂) u₀
    have h2 : cayleyFun z ((h₁ * h₂).1 • u₀) = ζ h₁ * (ζ h₂ * cayleyFun z u₀) := by
      rw [Subgroup.coe_mul, mul_smul, hζ_eq h₁, hζ_eq h₂]
    rw [h2, hu₀] at h1
    have hhalf : (1 / 2 : ℂ) ≠ 0 := by norm_num
    exact mul_right_cancel₀ hhalf (by linear_combination -h1)
  have hζ_one : ζ 1 = 1 := by
    have := hζ_mul 1 1
    rw [one_mul] at this
    exact mul_right_cancel₀ (hζ_ne 1) (by linear_combination -this)
  have hζ_pow : ∀ (h : H) (k : ℕ), ζ (h ^ k) = (ζ h) ^ k := by
    intro h k
    induction k with
    | zero => simp [hζ_one]
    | succ k ih => rw [pow_succ, pow_succ, hζ_mul, ih]
  have hζ_inj : Function.Injective ζ := by
    intro h₁ h₂ heq
    apply Subtype.ext
    apply eq_of_smul_eq_smul (α := ℍ)
    intro u
    apply (cayleyHomeo z).injective
    apply Subtype.ext
    change cayleyFun z (h₁.1 • u) = cayleyFun z (h₂.1 • u)
    rw [hζ_eq h₁, hζ_eq h₂, heq]
  have hζ_root : ∀ h : H, (ζ h) ^ m = 1 := by
    intro h
    rw [← hζ_pow, pow_card_eq_one, hζ_one]
  -- Every m-th root of unity in ℂ is in the range of ζ
  have hroot_mem : ∀ c : ℂ, c ^ m = 1 → ∃ h : H, ζ h = c := by
    let P : Polynomial ℂ := Polynomial.X ^ m - 1
    have hP_ne : P ≠ 0 := by
      intro h0
      have hdeg := congrArg Polynomial.natDegree h0
      have h1 : P.natDegree = m := by
        dsimp only [P]
        rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
        · exact Polynomial.natDegree_X_pow m
        · simp [hm_pos]
      rw [h1, Polynomial.natDegree_zero] at hdeg
      omega
    have hcard_le : P.roots.toFinset.card ≤ m := by
      calc P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := Polynomial.card_roots' P
        _ = m := by
            dsimp only [P]
            rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
            · exact Polynomial.natDegree_X_pow m
            · simp [hm_pos]
    let S_img : Finset ℂ := Finset.univ.image ζ
    have hS_sub : S_img ⊆ P.roots.toFinset := by
      intro c hc
      rcases Finset.mem_image.mp hc with ⟨h, _, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, hζ_root h]
    have hS_card : S_img.card = m := by
      rw [Finset.card_image_of_injective _ hζ_inj, Finset.card_univ]
    have hS_eq : S_img = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hS_sub (by omega)
    intro c hc
    have hc_mem : c ∈ S_img := by
      rw [hS_eq, Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      simp [P, hc]
    rcases Finset.mem_image.mp hc_mem with ⟨h, _, rfl⟩
    exact ⟨h, rfl⟩
  -- Choose radius r ∈ (0, 1) small enough
  obtain ⟨U₁, hU₁_open, hzU₁, hU₁_disj, _⟩ := exists_nhds_nonSingular_punctured Γ z
  let U₂ : Set ℍ := U₁ ∩ p ⁻¹' Ω
  have hU₂_open : IsOpen U₂ := hU₁_open.inter (hΩ_open.preimage continuous_quot_mk)
  have hzU₂ : z ∈ U₂ := ⟨hzU₁, hzΩ⟩
  have h0_nhds : (cayleyHomeo z) '' U₂ ∈ 𝓝 (⟨0, by simp⟩ : Metric.ball (0 : ℂ) 1) := by
    have hopen : IsOpen ((cayleyHomeo z) '' U₂) := (cayleyHomeo z).isOpen_image.mpr hU₂_open
    refine hopen.mem_nhds ⟨z, hzU₂, Subtype.ext (cayley_self z)⟩
  obtain ⟨r₀, hr₀_pos, hr₀_ball⟩ := Metric.mem_nhds_iff.mp h0_nhds
  let r : ℝ := min (r₀ / 2) (1 / 2)
  have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by norm_num)
  have hr_lt1 : r < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hr_ltr0 : r < r₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₀_pos)
  let K_ball : Set (Metric.ball (0 : ℂ) 1) := {w | ‖w.1‖ ≤ r}
  let V_ball : Set (Metric.ball (0 : ℂ) 1) := {w | ‖w.1‖ < r}
  have hK_sub : (cayleyHomeo z).symm '' K_ball ⊆ U₂ := by
    rintro u ⟨w, hw, rfl⟩
    have hw_in : w ∈ Metric.ball (⟨0, by simp⟩ : Metric.ball (0 : ℂ) 1) r₀ := by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right]
      exact lt_of_le_of_lt hw hr_ltr0
    obtain ⟨u', hu', hu'w⟩ := hr₀_ball hw_in
    rw [← hu'w, (cayleyHomeo z).symm_apply_apply]
    exact hu'
  let K : Set ℍ := (cayleyHomeo z).symm '' K_ball
  let V : Set ℍ := (cayleyHomeo z).symm '' V_ball
  have hK_compact : IsCompact K := by
    have hK_ball_compact : IsCompact K_ball := by
      have hcb : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall 0 r
      have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball (0 : ℂ) 1 := by
        intro c hc
        rw [Metric.mem_closedBall, dist_zero_right] at hc
        rw [Metric.mem_ball, dist_zero_right]
        exact lt_of_le_of_lt hc hr_lt1
      have hcomp := (Topology.IsInducing.subtypeVal (t := Metric.ball (0 : ℂ) 1)).isCompact_iff.mpr
        (by
          have heq : (Subtype.val '' K_ball) = Metric.closedBall (0 : ℂ) r := by
            ext c
            simp only [K_ball, Set.mem_image, Set.mem_ofPred_eq, Metric.mem_closedBall,
              dist_zero_right]
            constructor
            · rintro ⟨w, hw, rfl⟩; exact hw
            · intro hc; exact ⟨⟨c, hsub (by simpa [Metric.mem_closedBall] using hc)⟩, hc, rfl⟩
          rw [heq]; exact hcb)
      exact hcomp
    exact hK_ball_compact.image (cayleyHomeo z).symm.continuous
  have hV_open : IsOpen V := by
    have hV_ball_open : IsOpen V_ball :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    exact (cayleyHomeo z).symm.isOpen_image.mpr hV_ball_open
  have hV_sub_K : V ⊆ K := Set.image_mono (fun (w : Metric.ball (0 : ℂ) 1) (hw : ‖w.1‖ < r) ↦ le_of_lt hw)
  have hK_sub_U₁ : K ⊆ U₁ := hK_sub.trans Set.inter_subset_left
  have hK_sub_Ω : p '' K ⊆ Ω := by
    rintro _ ⟨u, hu, rfl⟩; exact (hK_sub hu).2
  -- Define continuous bijection fK : (p '' K) → Metric.closedBall (0 : ℂ) (r ^ m)
  have hpow_well_def : ∀ {u₁ u₂ : ℍ}, u₁ ∈ K → u₂ ∈ K → p u₁ = p u₂ →
      (cayleyFun z u₁) ^ m = (cayleyFun z u₂) ^ m := by
    intro u₁ u₂ hu₁ hu₂ hp_eq
    obtain ⟨g, hg⟩ := Quotient.exact hp_eq
    change g • u₂ = u₁ at hg
    have hgz : g • z = z := hU₁_disj g ⟨u₁, ⟨u₂, hK_sub_U₁ hu₂, hg⟩, hK_sub_U₁ hu₁⟩
    rw [← hg, hζ_eq ⟨g, hgz⟩, mul_pow, hζ_root ⟨g, hgz⟩, one_mul]
  let fK_fun : ↥(p '' K) → Metric.closedBall (0 : ℂ) (r ^ m) := fun x ↦
    let u := x.2.choose
    ⟨(cayleyFun z u) ^ m, by
      have huK : u ∈ K := x.2.choose_spec.1
      rcases huK with ⟨w, hw, hwu⟩
      have hcw : cayleyFun z u = w.1 := by
        rw [← hwu]
        exact congrArg Subtype.val ((cayleyHomeo z).apply_symm_apply w)
      rw [Metric.mem_closedBall, dist_zero_right, norm_pow, hcw]
      exact pow_le_pow_left₀ (norm_nonneg _) hw m⟩
  have hfK_apply : ∀ (u : ℍ) (hu : u ∈ K),
      (fK_fun ⟨p u, ⟨u, hu, rfl⟩⟩ : ℂ) = (cayleyFun z u) ^ m := by
    intro u hu
    dsimp only [fK_fun]
    have hspec := (⟨u, hu, rfl⟩ : p u ∈ p '' K).choose_spec
    exact hpow_well_def hspec.1 hu hspec.2
  have hfK_cont : Continuous fK_fun := by
    let qK : K → ↥(p '' K) := fun u ↦ ⟨p u.1, ⟨u.1, u.2, rfl⟩⟩
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    have hqK_cont : Continuous qK := Continuous.subtype_mk (continuous_quot_mk.comp continuous_subtype_val) _
    have hqK_surj : Function.Surjective qK := fun ⟨_, u, hu, rfl⟩ ↦ ⟨⟨u, hu⟩, rfl⟩
    have hqK_quot : Topology.IsQuotientMap qK := (hqK_cont.isClosedMap).isQuotientMap hqK_cont hqK_surj
    rw [hqK_quot.continuous_iff]
    refine Continuous.subtype_mk ?_ _
    have heq : (fun u : K ↦ (fK_fun (qK u) : ℂ)) = fun u : K ↦ (cayleyFun z u.1) ^ m := by
      funext ⟨u, hu⟩; exact hfK_apply u hu
    rw [heq]
    exact (((UpperHalfPlane.continuous_coe.comp continuous_subtype_val).sub continuous_const).div
      ((UpperHalfPlane.continuous_coe.comp continuous_subtype_val).sub continuous_const)
      (fun u ↦ cayley_denom_ne_zero z u.1)).pow m
  have hfK_bij : Function.Bijective fK_fun := by
    constructor
    · rintro ⟨x₁, u₁, hu₁, rfl⟩ ⟨x₂, u₂, hu₂, rfl⟩ heq
      apply Subtype.ext
      have h1 := congrArg Subtype.val heq
      rw [hfK_apply u₁ hu₁, hfK_apply u₂ hu₂] at h1
      by_cases hc₁ : cayleyFun z u₁ = 0
      · have hc₂ : cayleyFun z u₂ = 0 := by
          rw [hc₁, zero_pow (by omega)] at h1
          exact eq_zero_of_pow_eq_zero h1.symm
        have hu₁z : u₁ = z := (cayleyHomeo z).injective (Subtype.ext (by
          change cayleyFun z u₁ = cayleyFun z z; rw [hc₁, cayleyFun, sub_self, zero_div]))
        have hu₂z : u₂ = z := (cayleyHomeo z).injective (Subtype.ext (by
          change cayleyFun z u₂ = cayleyFun z z; rw [hc₂, cayleyFun, sub_self, zero_div]))
        change p u₁ = p u₂
        rw [hu₁z, hu₂z]
      · have hdiv : (cayleyFun z u₂ / cayleyFun z u₁) ^ m = 1 := by
          rw [div_pow, ← h1, div_self (pow_ne_zero m hc₁)]
        obtain ⟨h, hh⟩ := hroot_mem _ hdiv
        have hsmul : h.1 • u₁ = u₂ := by
          apply (cayleyHomeo z).injective
          apply Subtype.ext
          change cayleyFun z (h.1 • u₁) = cayleyFun z u₂
          rw [hζ_eq h, hh, div_mul_cancel₀ _ hc₁]
        change p u₁ = p u₂
        exact (Quotient.sound (show MulAction.orbitRel Γ ℍ u₂ u₁ from ⟨h.1, hsmul⟩)).symm
    · rintro ⟨v, hv⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hv
      obtain ⟨w, hwr, hwm⟩ := complex_pow_surj_ball hm_pos hr_pos v hv
      have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]; exact lt_of_le_of_lt hwr hr_lt1
      let u : ℍ := (cayleyHomeo z).symm ⟨w, hw_ball⟩
      have huK : u ∈ K := ⟨⟨w, hw_ball⟩, hwr, rfl⟩
      refine ⟨⟨p u, ⟨u, huK, rfl⟩⟩, Subtype.ext ?_⟩
      rw [hfK_apply u huK]
      have hcw : cayleyFun z u = w :=
        congrArg Subtype.val ((cayleyHomeo z).apply_symm_apply ⟨w, hw_ball⟩)
      rw [hcw, hwm]
  have : CompactSpace ↥(p '' K) :=
    isCompact_iff_compactSpace.mp (hK_compact.image continuous_quot_mk)
  let eK : ↥(p '' K) ≃ Metric.closedBall (0 : ℂ) (r ^ m) := Equiv.ofBijective fK_fun hfK_bij
  let hK_homeo : ↥(p '' K) ≃ₜ Metric.closedBall (0 : ℂ) (r ^ m) :=
    Continuous.homeoOfEquivCompactToT2 (f := eK) hfK_cont
  -- Restrict hK_homeo to W = p '' V
  let W : Set (MulAction.orbitRel.Quotient Γ ℍ) := p '' V
  have hW_open : IsOpen W := MulAction.isOpenQuotientMap_quotientMk.isOpenMap V hV_open
  have hzV : z ∈ V := ⟨⟨0, by simp⟩, by simpa [V_ball] using hr_pos, by
    apply (cayleyHomeo z).injective
    rw [(cayleyHomeo z).apply_symm_apply]
    exact Subtype.ext (cayley_self z).symm⟩
  have hzW : p z ∈ W := ⟨z, hzV, rfl⟩
  have hW_sub_K : W ⊆ p '' K := Set.image_mono hV_sub_K
  have hW_sub_Ω : W ⊆ Ω := hW_sub_K.trans hK_sub_Ω
  have hρ_pos : 0 < r ^ m := pow_pos hr_pos m
  have hW_mem_ball : ∀ x : W, (hK_homeo ⟨x.1, hW_sub_K x.2⟩ : ℂ) ∈ Metric.ball (0 : ℂ) (r ^ m) := by
    rintro ⟨_, u, huV, rfl⟩
    rw [mem_ball_zero_iff]
    change ‖(fK_fun ⟨p u, ⟨u, hV_sub_K huV, rfl⟩⟩ : ℂ)‖ < r ^ m
    rw [hfK_apply u (hV_sub_K huV), norm_pow]
    rcases huV with ⟨w, hw, rfl⟩
    have hcw : cayleyFun z ((cayleyHomeo z).symm w) = w.1 :=
      congrArg Subtype.val ((cayleyHomeo z).apply_symm_apply w)
    rw [hcw]
    exact pow_lt_pow_left₀ hw (norm_nonneg _) (by omega)
  have hball_mem_W : ∀ v : Metric.ball (0 : ℂ) (r ^ m),
      (hK_homeo.symm ⟨v.1, Metric.ball_subset_closedBall v.2⟩ : MulAction.orbitRel.Quotient Γ ℍ) ∈ W := by
    intro v
    set y := hK_homeo.symm ⟨v.1, Metric.ball_subset_closedBall v.2⟩
    rcases y.2 with ⟨u, huK, huy⟩
    have hfv : (fK_fun y : ℂ) = v.1 :=
      congrArg Subtype.val (hK_homeo.apply_symm_apply ⟨v.1, Metric.ball_subset_closedBall v.2⟩)
    have hcu : (cayleyFun z u) ^ m = v.1 := by
      have : y = ⟨p u, ⟨u, huK, rfl⟩⟩ := Subtype.ext huy.symm
      rw [this, hfK_apply u huK] at hfv
      exact hfv
    have hnorm_lt : ‖cayleyFun z u‖ < r := by
      have h1 : ‖cayleyFun z u‖ ^ m < r ^ m := by
        rw [← norm_pow, hcu]
        exact mem_ball_zero_iff.mp v.2
      by_contra hge
      push Not at hge
      exact not_lt_of_ge (pow_le_pow_left₀ hr_pos.le hge m) h1
    have huV : u ∈ V := by
      refine ⟨cayleyHomeo z u, hnorm_lt, (cayleyHomeo z).symm_apply_apply u⟩
    exact ⟨u, huV, huy⟩
  let φ : W ≃ₜ Metric.ball (0 : ℂ) (r ^ m) :=
    { toFun := fun x ↦ ⟨(hK_homeo ⟨x.1, hW_sub_K x.2⟩ : ℂ), hW_mem_ball x⟩
      invFun := fun v ↦ ⟨(hK_homeo.symm ⟨v.1, Metric.ball_subset_closedBall v.2⟩).1, hball_mem_W v⟩
      left_inv := fun x ↦ by
        apply Subtype.ext
        have := congrArg Subtype.val (hK_homeo.symm_apply_apply ⟨x.1, hW_sub_K x.2⟩)
        exact this
      right_inv := fun v ↦ by
        apply Subtype.ext
        have := congrArg Subtype.val (hK_homeo.apply_symm_apply ⟨v.1, Metric.ball_subset_closedBall v.2⟩)
        exact this
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (hK_homeo.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        exact continuous_subtype_val.comp (hK_homeo.symm.continuous.comp
          (Continuous.subtype_mk continuous_subtype_val _)) }
  refine ⟨W, r ^ m, hρ_pos, hW_open, hzW, hW_sub_Ω, φ, ?_⟩
  change (fK_fun ⟨p z, ⟨z, hV_sub_K hzV, rfl⟩⟩ : ℂ) = 0
  rw [hfK_apply z (hV_sub_K hzV)]
  have : cayleyFun z z = 0 := cayley_self z
  rw [this, zero_pow (by omega)]

end LocalDiskChart

/-! ### Path avoidance of isolated points with disk charts -/

section PathAvoidance

private lemma line_seg_in_ball {ρ : ℝ} {u v : ℂ}
    (hu : u ∈ Metric.ball (0 : ℂ) ρ) (hv : v ∈ Metric.ball (0 : ℂ) ρ) (t : unitInterval) :
    ((1 - (t : ℝ)) : ℂ) * u + ((t : ℝ) : ℂ) * v ∈ Metric.ball (0 : ℂ) ρ := by
  rw [Metric.mem_ball, dist_zero_right] at hu hv ⊢
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : 0 ≤ 1 - (t : ℝ) := by linarith [t.2.2]
  calc ‖((1 - (t : ℝ)) : ℂ) * u + ((t : ℝ) : ℂ) * v‖
      ≤ ‖((1 - (t : ℝ)) : ℂ) * u‖ + ‖((t : ℝ) : ℂ) * v‖ := norm_add_le _ _
    _ = (1 - (t : ℝ)) * ‖u‖ + (t : ℝ) * ‖v‖ := by
        rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    _ < (1 - (t : ℝ)) * ρ + (t : ℝ) * ρ := by
        by_cases h0 : (t : ℝ) = 0
        · rw [h0]; linarith
        · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne ht0 (Ne.symm h0)
          nlinarith
    _ = ρ := by ring

private lemma line_seg_ne_zero_of_not_neg_mul {u v : ℂ} (hu : u ≠ 0) (hv : v ≠ 0)
    (h : ∀ c : ℝ, 0 < c → v ≠ -(c : ℂ) * u) (t : unitInterval) :
    ((1 - (t : ℝ)) : ℂ) * u + ((t : ℝ) : ℂ) * v ≠ 0 := by
  intro h0
  by_cases ht0 : (t : ℝ) = 0
  · simp [ht0] at h0; exact hu h0
  · by_cases ht1 : (t : ℝ) = 1
    · simp [ht1] at h0; exact hv h0
    · have hpos0 : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hpos1 : 0 < 1 - (t : ℝ) := by
        have : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
        linarith
      have hdiv : v = -(((1 - (t : ℝ)) / (t : ℝ) : ℝ) : ℂ) * u := by
        have ht_ne : ((t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos0.ne'
        push_cast
        field_simp [ht_ne]
        linear_combination h0
      exact h ((1 - (t : ℝ)) / (t : ℝ)) (div_pos hpos1 hpos0) hdiv

private lemma exists_path_ball_avoid_zero {ρ : ℝ} {u v : Metric.ball (0 : ℂ) ρ}
    (hu : u.1 ≠ 0) (hv : v.1 ≠ 0) :
    ∃ η : Path u v, ∀ t : unitInterval, (η t).1 ≠ 0 := by
  by_cases h : ∀ c : ℝ, 0 < c → v.1 ≠ -(c : ℂ) * u.1
  · refine ⟨{
      toFun := fun t ↦ ⟨((1 - (t : ℝ)) : ℂ) * u.1 + ((t : ℝ) : ℂ) * v.1,
        line_seg_in_ball u.2 v.2 t⟩
      continuous_toFun := Continuous.subtype_mk (by fun_prop) _
      source' := Subtype.ext (by simp)
      target' := Subtype.ext (by simp) },
      fun t ↦ line_seg_ne_zero_of_not_neg_mul hu hv h t⟩
  · push Not at h
    obtain ⟨c, hc_pos, hvu⟩ := h
    let w : Metric.ball (0 : ℂ) ρ := ⟨Complex.I * u.1, by
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_I, one_mul]
      exact mem_ball_zero_iff.mp u.2⟩
    have hw_ne : w.1 ≠ 0 := mul_ne_zero Complex.I_ne_zero hu
    have h1 : ∀ d : ℝ, 0 < d → w.1 ≠ -(d : ℂ) * u.1 := by
      intro d _ heq
      have hI : Complex.I = -(d : ℂ) := mul_right_cancel₀ hu heq
      have := congrArg Complex.im hI
      simp at this
    have h2 : ∀ d : ℝ, 0 < d → v.1 ≠ -(d : ℂ) * w.1 := by
      intro d _ heq
      rw [hvu] at heq
      have hI : -(c : ℂ) = -(d : ℂ) * Complex.I := mul_right_cancel₀ hu (by
        linear_combination heq)
      have := congrArg Complex.re hI
      simp at this
      linarith
    let η₁ : Path u w :=
      { toFun := fun t ↦ ⟨((1 - (t : ℝ)) : ℂ) * u.1 + ((t : ℝ) : ℂ) * w.1,
          line_seg_in_ball u.2 w.2 t⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    let η₂ : Path w v :=
      { toFun := fun t ↦ ⟨((1 - (t : ℝ)) : ℂ) * w.1 + ((t : ℝ) : ℂ) * v.1,
          line_seg_in_ball w.2 v.2 t⟩
        continuous_toFun := Continuous.subtype_mk (by fun_prop) _
        source' := Subtype.ext (by simp)
        target' := Subtype.ext (by simp) }
    refine ⟨η₁.trans η₂, fun t ↦ ?_⟩
    rw [Path.trans_apply]
    split_ifs
    · exact line_seg_ne_zero_of_not_neg_mul hu hw_ne h1 _
    · exact line_seg_ne_zero_of_not_neg_mul hw_ne hv h2 _

private lemma homotopic_in_ball {ρ : ℝ} {u v : Metric.ball (0 : ℂ) ρ} (p₁ p₂ : Path u v) :
    p₁.Homotopic p₂ := by
  refine ⟨{
    toFun := fun st ↦ ⟨((1 - (st.1 : ℝ)) : ℂ) * (p₁ st.2).1 + ((st.1 : ℝ) : ℂ) * (p₂ st.2).1,
      line_seg_in_ball (p₁ st.2).2 (p₂ st.2).2 st.1⟩
    continuous_toFun := Continuous.subtype_mk (by fun_prop) _
    map_zero_left := fun t ↦ Subtype.ext (by simp)
    map_one_left := fun t ↦ Subtype.ext (by simp)
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · apply Subtype.ext; simp [p₁.source, p₂.source]; ring
      · apply Subtype.ext; simp [p₁.target, p₂.target]; ring }⟩

/-- Restrict a path `γ : Path x₀ x₁` linearly to the subinterval `[a, b] ⊆ [0, 1]`. -/
private noncomputable def subPath {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (a b : unitInterval) (_hab : a ≤ b) : Path (γ a) (γ b) where
  toFun t := γ ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    constructor
    · nlinarith [t.2.1, t.2.2, a.2.1, b.2.1]
    · nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩
  continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by fun_prop) _)
  source' := by simp
  target' := by simp

private lemma subPath_mem_image {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) (a b : unitInterval) (hab : a ≤ b) (t : unitInterval) :
    ∃ s ∈ Set.Icc a b, subPath γ a b hab t = γ s := by
  let s : unitInterval := ⟨(1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ), by
    constructor
    · nlinarith [t.2.1, t.2.2, a.2.1, b.2.1]
    · nlinarith [t.2.1, t.2.2, a.2.2, b.2.2]⟩
  refine ⟨s, ⟨?_, ?_⟩, rfl⟩
  · change (a : ℝ) ≤ (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)
    nlinarith [t.2.1, t.2.2, show (a : ℝ) ≤ (b : ℝ) from hab]
  · change (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ) ≤ (b : ℝ)
    nlinarith [t.2.1, t.2.2, show (a : ℝ) ≤ (b : ℝ) from hab]

private lemma subPath_homotopic_trans {X : Type*} [TopologicalSpace X] {x₀ x₁ : X}
    (γ : Path x₀ x₁) {a c b : unitInterval} (hac : a ≤ c) (hcb : c ≤ b) :
    (subPath γ a b (hac.trans hcb)).Homotopic
      ((subPath γ a c hac).trans (subPath γ c b hcb)) := by
  let p := subPath γ a b (hac.trans hcb)
  let q := (subPath γ a c hac).trans (subPath γ c b hcb)
  -- Linear homotopy in the parameter space `unitInterval` between the two parameterizations!
  let param_p (t : unitInterval) : ℝ := (1 - (t : ℝ)) * (a : ℝ) + (t : ℝ) * (b : ℝ)
  let param_q (t : unitInterval) : ℝ :=
    if (t : ℝ) ≤ 1 / 2 then
      (1 - 2 * (t : ℝ)) * (a : ℝ) + (2 * (t : ℝ)) * (c : ℝ)
    else
      (1 - (2 * (t : ℝ) - 1)) * (c : ℝ) + (2 * (t : ℝ) - 1) * (b : ℝ)
  have hp_mem : ∀ t : unitInterval, param_p t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    constructor <;> nlinarith [t.2.1, t.2.2, a.2.1, a.2.2, b.2.1, b.2.2]
  have hq_mem : ∀ t : unitInterval, param_q t ∈ Set.Icc (0 : ℝ) 1 := fun t ↦ by
    dsimp only [param_q]
    split_ifs with h
    · constructor <;> nlinarith [t.2.1, h, a.2.1, a.2.2, c.2.1, c.2.2]
    · push Not at h
      constructor <;> nlinarith [t.2.2, h, c.2.1, c.2.2, b.2.1, b.2.2]
  have hq_cont : Continuous param_q := by
    refine continuous_if_le continuous_subtype_val continuous_const
      (by fun_prop) (by fun_prop) ?_
    intro t ht
    rw [ht]
    ring
  have hq_eq : ∀ t : unitInterval, q t = γ ⟨param_q t, hq_mem t⟩ := by
    intro t
    change ((subPath γ a c hac).trans (subPath γ c b hcb)) t = _
    rw [Path.trans_apply]
    split_ifs with h
    · simp only [subPath, Path.coe_mk_mk, param_q, h, ↓reduceIte]
    · simp only [subPath, Path.coe_mk_mk, param_q, h, ↓reduceIte]
  have hmem : ∀ st : unitInterval × unitInterval,
      (1 - (st.1 : ℝ)) * param_p st.2 + (st.1 : ℝ) * param_q st.2 ∈ Set.Icc (0 : ℝ) 1 := fun st ↦ by
    have hp := hp_mem st.2
    have hq := hq_mem st.2
    constructor <;> nlinarith [st.1.2.1, st.1.2.2, hp.1, hp.2, hq.1, hq.2]
  refine ⟨{
    toFun := fun st ↦ γ ⟨(1 - (st.1 : ℝ)) * param_p st.2 + (st.1 : ℝ) * param_q st.2, hmem st⟩
    continuous_toFun := γ.continuous.comp (Continuous.subtype_mk (by
      exact (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (by dsimp only [param_p]; fun_prop)).add
        ((continuous_subtype_val.comp continuous_fst).mul
          (hq_cont.comp continuous_snd)))) _)
    map_zero_left := fun t ↦ by simp [subPath, param_p]
    map_one_left := fun t ↦ by
      change γ ⟨(1 - ((1 : unitInterval) : ℝ)) * param_p t +
        ((1 : unitInterval) : ℝ) * param_q t, hmem (1, t)⟩ = q t
      rw [hq_eq t]
      congr 1; apply Subtype.ext; simp
    prop' := fun s t ht ↦ by
      rcases ht with rfl | rfl
      · have hp0 : param_p 0 = (a : ℝ) := by simp [param_p]
        have hq0 : param_q 0 = (a : ℝ) := by simp [param_q]
        dsimp only
        have : (1 - (s : ℝ)) * param_p 0 + (s : ℝ) * param_q 0 = (a : ℝ) := by
          rw [hp0, hq0]; ring
        simp [subPath, this]
      · have hp1 : param_p 1 = (b : ℝ) := by simp [param_p]
        have hq1 : param_q 1 = (b : ℝ) := by
          dsimp only [param_q]
          rw [if_neg (by norm_num)]
          simp
          ring
        dsimp only
        have : (1 - (s : ℝ)) * param_p 1 + (s : ℝ) * param_q 1 = (b : ℝ) := by
          rw [hp1, hq1]; ring
        simp [subPath, this] }⟩

private lemma avoid_single_point {X : Type*} [TopologicalSpace X] [T2Space X]
    {x₀ x : X} {W : Set X} {ρ : ℝ} (hρ : 0 < ρ) (hW_open : IsOpen W) (hxW : x ∈ W)
    (φ : W ≃ₜ Metric.ball (0 : ℂ) ρ) (hφx : (φ ⟨x, hxW⟩ : ℂ) = 0)
    (hx₀W : x₀ ∉ W) (γ : Path x₀ x₀) :
    ∃ γ' : Path x₀ x₀, γ'.Homotopic γ ∧ (∀ t : unitInterval, γ' t ≠ x) ∧
      (∀ t : unitInterval, γ' t ∈ W ∨ ∃ s : unitInterval, γ' t = γ s) := by
  -- Define closed compact subset B₂ = φ⁻¹(closedBall 0 (ρ/2)) inside W
  let B₂_sub : Set (Metric.ball (0 : ℂ) ρ) := {w | ‖w.1‖ ≤ ρ / 2}
  have hB₂_compact : IsCompact (Subtype.val '' (φ.symm '' B₂_sub) : Set X) := by
    have hcb : IsCompact (Metric.closedBall (0 : ℂ) (ρ / 2)) := isCompact_closedBall 0 (ρ / 2)
    have hB₂_sub_comp : IsCompact B₂_sub := by
      refine (Topology.IsInducing.subtypeVal (t := Metric.ball (0 : ℂ) ρ)).isCompact_iff.mpr ?_
      have heq : Subtype.val '' B₂_sub = Metric.closedBall (0 : ℂ) (ρ / 2) := by
        ext c
        simp only [B₂_sub, Set.mem_image, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hc
          exact ⟨⟨c, by rw [Metric.mem_ball, dist_zero_right]; linarith⟩, hc, rfl⟩
      rw [heq]; exact hcb
    exact (hB₂_sub_comp.image φ.symm.continuous).image continuous_subtype_val
  let B₂ : Set X := Subtype.val '' (φ.symm '' B₂_sub)
  have hB₂_closed : IsClosed B₂ := hB₂_compact.isClosed
  have hx_mem_B₂ : x ∈ B₂ := by
    refine ⟨⟨x, hxW⟩, ⟨φ ⟨x, hxW⟩, ?_, φ.symm_apply_apply ⟨x, hxW⟩⟩, rfl⟩
    change ‖(φ ⟨x, hxW⟩ : ℂ)‖ ≤ ρ / 2
    rw [hφx, norm_zero]
    linarith
  have hB₂_sub_W : B₂ ⊆ W := by
    rintro _ ⟨y, _, rfl⟩; exact y.2
  have hx₀_not_B₂ : x₀ ∉ B₂ := fun h ↦ hx₀W (hB₂_sub_W h)
  -- Open cover of unitInterval by γ⁻¹(W) and γ⁻¹(B₂ᶜ)
  let cov : Fin 2 → Set unitInterval := ![γ ⁻¹' W, γ ⁻¹' B₂ᶜ]
  have hcov_open : ∀ i : Fin 2, IsOpen (cov i) := by
    intro i; fin_cases i
    · exact hW_open.preimage γ.continuous
    · exact hB₂_closed.isOpen_compl.preimage γ.continuous
  have hcov_univ : Set.univ ⊆ ⋃ i : Fin 2, cov i := by
    intro t _
    by_cases ht : γ t ∈ W
    · exact Set.mem_iUnion.mpr ⟨0, ht⟩
    · exact Set.mem_iUnion.mpr ⟨1, fun h ↦ ht (hB₂_sub_W h)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_univ hcov_open hcov_univ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, Nat.cast_zero] at hN
    exact not_lt_of_ge (div_nonneg zero_le_one hδ_pos.le) hN
  have hN_inv : (1 : ℝ) / N < δ := by
    have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
    rw [div_lt_iff₀ hN_pos_r]
    have := (div_lt_iff₀ hδ_pos).mp hN
    linarith
  -- Grid points grid k = k / N for 0 ≤ k ≤ N
  let grid (k : ℕ) : unitInterval :=
    ⟨min ((k : ℝ) / N) 1, by
      constructor
      · exact le_min (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg N)) zero_le_one
      · exact min_le_right _ _⟩
  have hgrid_mono : Monotone grid := fun i j hij ↦ by
    change min ((i : ℝ) / N) 1 ≤ min ((j : ℝ) / N) 1
    exact min_le_min_right 1 (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N))
  have hgrid_zero : grid 0 = 0 := Subtype.ext (by simp [grid])
  have hgrid_N : grid N = 1 := Subtype.ext (by
    change min ((N : ℝ) / N) 1 = 1
    rw [div_self (Nat.cast_ne_zero.mpr hN_pos.ne'), min_self])
  have hgrid_val : ∀ k ≤ N, (grid k : ℝ) = (k : ℝ) / N := fun k hk ↦ by
    dsimp only [grid]
    exact min_eq_left ((div_le_one (Nat.cast_pos.mpr hN_pos)).mpr (Nat.cast_le.mpr hk))
  have hgrid_cov : ∀ k < N,
      (∀ s ∈ Set.Icc (grid k) (grid (k + 1)), γ s ∈ W) ∨
      (∀ s ∈ Set.Icc (grid k) (grid (k + 1)), γ s ∉ B₂) := by
    intro k hk
    obtain ⟨i, hi⟩ := hleb (grid k) (Set.mem_univ _)
    have hsub : Set.Icc (grid k) (grid (k + 1)) ⊆ Metric.ball (grid k) δ := by
      intro s hs
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (show (grid k : ℝ) ≤ (s : ℝ) from hs.1))]
      have h1 : (s : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N := by
        rw [← hgrid_val (k + 1) (by omega)]; exact hs.2
      have h2 : (grid k : ℝ) = (k : ℝ) / N := hgrid_val k (by omega)
      rw [h2]
      push_cast at h1
      calc (s : ℝ) - (k : ℝ) / N ≤ ((k : ℝ) + 1) / N - (k : ℝ) / N := by linarith
        _ = 1 / N := by ring
        _ < δ := hN_inv
    fin_cases i
    · left; exact fun s hs ↦ hi (hsub hs)
    · right; exact fun s hs ↦ hi (hsub hs)
  -- Strong induction on d = b - a for 0 ≤ a ≤ b ≤ N with γ(grid a) ∉ B₂ and γ(grid b) ∉ B₂
  have hind : ∀ d : ℕ, ∀ (a b : ℕ), b - a = d → (hab : a ≤ b) → b ≤ N →
      γ (grid a) ∉ B₂ → γ (grid b) ∉ B₂ →
      ∃ η : Path (γ (grid a)) (γ (grid b)),
        η.Homotopic (subPath γ (grid a) (grid b) (hgrid_mono hab)) ∧
        (∀ t : unitInterval, η t ≠ x) ∧
        (∀ t : unitInterval, η t ∈ W ∨ ∃ s : unitInterval, η t = γ s) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro a b hba hab hbN haB hbB
      by_cases heq : a = b
      · subst heq
        refine ⟨Path.refl (γ (grid a)), ?_, fun _ h ↦ haB (h ▸ hx_mem_B₂),
          fun _ ↦ Or.inr ⟨grid a, rfl⟩⟩
        have hsub_eq : subPath γ (grid a) (grid a) (hgrid_mono le_rfl) = Path.refl (γ (grid a)) := by
          ext t
          change γ ⟨(1 - (t : ℝ)) * (grid a : ℝ) + (t : ℝ) * (grid a : ℝ), _⟩ = γ (grid a)
          congr 1; apply Subtype.ext; ring
        rw [hsub_eq]
      · have halt : a < b := lt_of_le_of_ne hab heq
        -- Pick smallest c with a < c ≤ b and γ (grid c) ∉ B₂
        classical
        have hex_c : ∃ k : ℕ, a < k ∧ k ≤ b ∧ γ (grid k) ∉ B₂ := ⟨b, halt, le_rfl, hbB⟩
        let c : ℕ := Nat.find hex_c
        have hc_spec : a < c ∧ c ≤ b ∧ γ (grid c) ∉ B₂ := Nat.find_spec hex_c
        have hc_min : ∀ k, a < k → k < c → γ (grid k) ∈ B₂ := by
          intro k hak hkc
          by_contra hkB
          exact Nat.find_min hex_c hkc ⟨hak, le_trans (le_of_lt hkc) hc_spec.2.1, hkB⟩
        -- Apply IH to [c, b]
        have hcb_lt : b - c < d := by omega
        obtain ⟨η₂, hη₂_hom, hη₂_ne, hη₂_mem⟩ :=
          ih (b - c) hcb_lt c b rfl hc_spec.2.1 hbN hc_spec.2.2 hbB
        -- Build η₁ on [a, c]
        have hη₁ : ∃ η₁ : Path (γ (grid a)) (γ (grid c)),
            η₁.Homotopic (subPath γ (grid a) (grid c) (hgrid_mono (le_of_lt hc_spec.1))) ∧
            (∀ t : unitInterval, η₁ t ≠ x) ∧
            (∀ t : unitInterval, η₁ t ∈ W ∨ ∃ s : unitInterval, η₁ t = γ s) := by
          by_cases havoid : ∀ s ∈ Set.Icc (grid a) (grid c), γ s ∉ B₂
          · refine ⟨subPath γ (grid a) (grid c) (hgrid_mono (le_of_lt hc_spec.1)),
              Path.Homotopic.refl _, ?_, ?_⟩
            · intro t hx
              obtain ⟨s, hs, hst⟩ := subPath_mem_image γ (grid a) (grid c) _ t
              rw [hst] at hx
              exact havoid s hs (hx ▸ hx_mem_B₂)
            · intro t
              obtain ⟨s, _, hst⟩ := subPath_mem_image γ (grid a) (grid c) _ t
              exact Or.inr ⟨s, hst⟩
          · -- Every subinterval [grid k, grid (k+1)] for a ≤ k < c must map into W!
            have hW_all : ∀ s ∈ Set.Icc (grid a) (grid c), γ s ∈ W := by
              intro s hs
              have hex_k : ∃ k, a ≤ k ∧ k < c ∧ s ∈ Set.Icc (grid k) (grid (k + 1)) := by
                -- Since s ∈ [a/N, c/N], let k = min (c - 1) (Nat.floor (s * N))
                have hsc : (s : ℝ) ≤ (c : ℝ) / N := by
                  rw [← hgrid_val c (by omega)]; exact hs.2
                have hsa : (a : ℝ) / N ≤ (s : ℝ) := by
                  rw [← hgrid_val a (by omega)]; exact hs.1
                by_cases hs_end : s = grid c
                · refine ⟨c - 1, by omega, by omega, ?_, ?_⟩
                  · rw [hs_end]; exact hgrid_mono (by omega)
                  · rw [hs_end, show c - 1 + 1 = c by omega]
                · have hs_lt : (s : ℝ) < (c : ℝ) / N := by
                    refine lt_of_le_of_ne hsc ?_
                    intro heq
                    exact hs_end (Subtype.ext (by rw [hgrid_val c (by omega)]; exact heq))
                  let k := Nat.floor ((s : ℝ) * N)
                  have hN_pos_r : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
                  have hk_le : (k : ℝ) ≤ (s : ℝ) * N := Nat.floor_le (mul_nonneg s.2.1 hN_pos_r.le)
                  have hk_gt : (s : ℝ) * N < (k : ℝ) + 1 := Nat.lt_floor_add_one _
                  have ha_le_k : a ≤ k := by
                    have h1 : (a : ℝ) ≤ (s : ℝ) * N := (div_le_iff₀ hN_pos_r).mp hsa
                    exact Nat.le_floor h1
                  have hk_lt_c : k < c := by
                    have h1 : (s : ℝ) * N < (c : ℝ) := (lt_div_iff₀ hN_pos_r).mp hs_lt
                    have h2 : (k : ℝ) < (c : ℝ) := lt_of_le_of_lt hk_le h1
                    exact Nat.cast_lt.mp h2
                  refine ⟨k, ha_le_k, hk_lt_c, ?_, ?_⟩
                  · change (grid k : ℝ) ≤ (s : ℝ)
                    rw [hgrid_val k (by omega)]
                    exact (div_le_iff₀ hN_pos_r).mpr hk_le
                  · change (s : ℝ) ≤ (grid (k + 1) : ℝ)
                    rw [hgrid_val (k + 1) (by omega)]
                    rw [le_div_iff₀ hN_pos_r]
                    push_cast; linarith
              obtain ⟨k, hak, hkc, hsk⟩ := hex_k
              rcases hgrid_cov k (by omega) with hW | hnotB
              · exact hW s hsk
              · exfalso
                by_cases hka : a < k
                · exact hnotB (grid k) ⟨le_rfl, hgrid_mono (Nat.le_succ k)⟩ (hc_min k hka hkc)
                · have hka_eq : k = a := by omega
                  subst hka_eq
                  by_cases hc1 : k + 1 < c
                  · exact hnotB (grid (k + 1)) ⟨hgrid_mono (Nat.le_succ k), le_rfl⟩
                      (hc_min (k + 1) (Nat.lt_succ_self k) hc1)
                  · have hc_eq : c = k + 1 := by omega
                    rw [hc_eq] at havoid
                    exact havoid hnotB
            -- Lift subPath γ (grid a) (grid c) into W, then via φ into Metric.ball 0 ρ
            have hgaW : γ (grid a) ∈ W := hW_all (grid a) ⟨le_rfl, hgrid_mono (le_of_lt hc_spec.1)⟩
            have hgcW : γ (grid c) ∈ W := hW_all (grid c) ⟨hgrid_mono (le_of_lt hc_spec.1), le_rfl⟩
            let hmemW : ∀ t : unitInterval,
                subPath γ (grid a) (grid c) (hgrid_mono (le_of_lt hc_spec.1)) t ∈ W := fun t ↦ by
              obtain ⟨s, hs, hst⟩ := subPath_mem_image γ (grid a) (grid c) _ t
              rw [hst]; exact hW_all s hs
            let p_W : Path (⟨γ (grid a), hgaW⟩ : W) (⟨γ (grid c), hgcW⟩ : W) :=
              { toFun := fun t ↦ ⟨subPath γ (grid a) (grid c) (hgrid_mono (le_of_lt hc_spec.1)) t,
                  hmemW t⟩
                continuous_toFun := Continuous.subtype_mk
                  (subPath γ (grid a) (grid c) (hgrid_mono (le_of_lt hc_spec.1))).continuous hmemW
                source' := Subtype.ext (by simp [subPath])
                target' := Subtype.ext (by simp [subPath]) }
            let p_ball : Path (φ ⟨γ (grid a), hgaW⟩) (φ ⟨γ (grid c), hgcW⟩) :=
              p_W.map φ.continuous
            have hu_ne : (φ ⟨γ (grid a), hgaW⟩ : ℂ) ≠ 0 := by
              intro h0
              have hxa : γ (grid a) = x :=
                congrArg Subtype.val (φ.injective (Subtype.ext (h0.trans hφx.symm)))
              exact haB (hxa.symm ▸ hx_mem_B₂)
            have hv_ne : (φ ⟨γ (grid c), hgcW⟩ : ℂ) ≠ 0 := by
              intro h0
              have hxc : γ (grid c) = x :=
                congrArg Subtype.val (φ.injective (Subtype.ext (h0.trans hφx.symm)))
              exact hc_spec.2.2 (hxc.symm ▸ hx_mem_B₂)
            obtain ⟨η_ball, hη_ball_ne⟩ := exists_path_ball_avoid_zero hu_ne hv_ne
            have hhom_ball : η_ball.Homotopic p_ball := homotopic_in_ball η_ball p_ball
            let f_emb : Metric.ball (0 : ℂ) ρ → X := Subtype.val ∘ φ.symm
            have hf_cont : Continuous f_emb := continuous_subtype_val.comp φ.symm.continuous
            have hfa : γ (grid a) = f_emb (φ ⟨γ (grid a), hgaW⟩) :=
              (congrArg Subtype.val (φ.symm_apply_apply ⟨γ (grid a), hgaW⟩)).symm
            have hfc : γ (grid c) = f_emb (φ ⟨γ (grid c), hgcW⟩) :=
              (congrArg Subtype.val (φ.symm_apply_apply ⟨γ (grid c), hgcW⟩)).symm
            let η₁ : Path (γ (grid a)) (γ (grid c)) := (η_ball.map hf_cont).cast hfa hfc
            have hp_eq : (p_ball.map hf_cont).cast hfa hfc =
                subPath γ (grid a) (grid c) (hgrid_mono (le_of_lt hc_spec.1)) := by
              ext t
              change (φ.symm (φ (p_W t))).1 = _
              rw [φ.symm_apply_apply]
              rfl
            refine ⟨η₁, ?_, ?_, ?_⟩
            · rcases hhom_ball with ⟨H⟩
              refine ⟨{
                toFun := fun st ↦ f_emb (H st)
                continuous_toFun := hf_cont.comp H.continuous
                map_zero_left := fun t ↦ congrArg f_emb (H.apply_zero t)
                map_one_left := fun t ↦ by
                  have h1 := congrArg f_emb (H.apply_one t)
                  have h2 := congrFun (congrArg DFunLike.coe hp_eq) t
                  exact h1.trans h2
                prop' := fun s t ht ↦ by
                  rcases ht with rfl | rfl
                  · exact congrArg f_emb (H.prop s 0 (.inl rfl))
                  · exact congrArg f_emb (H.prop s 1 (.inr rfl)) }⟩
            · intro t hx_eq
              have h1 : φ.symm (η_ball t) = ⟨x, hxW⟩ := Subtype.ext hx_eq
              have h2 : η_ball t = φ ⟨x, hxW⟩ := (φ.symm_apply_eq.mp h1)
              exact hη_ball_ne t (by rw [h2, hφx])
            · intro t
              exact Or.inl (φ.symm (η_ball t)).2
        obtain ⟨η₁, hη₁_hom, hη₁_ne, hη₁_mem⟩ := hη₁
        refine ⟨η₁.trans η₂, ?_, ?_, ?_⟩
        · exact (hη₁_hom.hcomp hη₂_hom).trans
            (subPath_homotopic_trans γ (hgrid_mono (le_of_lt hc_spec.1)) (hgrid_mono hc_spec.2.1)).symm
        · intro t
          rw [Path.trans_apply]
          split_ifs
          · exact hη₁_ne _
          · exact hη₂_ne _
        · intro t
          rw [Path.trans_apply]
          split_ifs
          · exact hη₁_mem _
          · exact hη₂_mem _
  -- Apply hind to a = 0, b = N
  have hγ0 : x₀ = γ (grid 0) := by rw [hgrid_zero]; exact γ.source.symm
  have hγN : x₀ = γ (grid N) := by rw [hgrid_N]; exact γ.target.symm
  obtain ⟨η, hη_hom, hη_ne, hη_mem⟩ := hind N 0 N (by omega) (Nat.zero_le N) le_rfl
    (by rwa [← hγ0]) (by rwa [← hγN])
  have hsub_full : (subPath γ (grid 0) (grid N) (hgrid_mono (Nat.zero_le N))).cast hγ0 hγN = γ := by
    ext t
    change γ ⟨(1 - (t : ℝ)) * (grid 0 : ℝ) + (t : ℝ) * (grid N : ℝ), _⟩ = γ t
    rw [hgrid_zero, hgrid_N]
    congr 1; apply Subtype.ext; simp
  refine ⟨η.cast hγ0 hγN, ?_, fun t ↦ hη_ne t, fun t ↦ hη_mem t⟩
  rcases hη_hom with ⟨H⟩
  refine ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun t ↦ H.apply_zero t
    map_one_left := fun t ↦ (H.apply_one t).trans (congrFun (congrArg DFunLike.coe hsub_full) t)
    prop' := fun s t ht ↦ H.prop s t ht }⟩

private lemma avoid_singular_set (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]
    [CompactSpace (PSL(2, ℝ) ⧸ Γ)]
    {z₀ : ℍ} (hz₀ : MulAction.stabilizer Γ z₀ = ⊥)
    (γ : Path (Quotient.mk (MulAction.orbitRel Γ ℍ) z₀)
      (Quotient.mk (MulAction.orbitRel Γ ℍ) z₀)) :
    let p : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk _
    let singSet : Set (MulAction.orbitRel.Quotient Γ ℍ) :=
      p '' {z : ℍ | MulAction.stabilizer Γ z ≠ ⊥}
    ∃ γ' : Path (p z₀) (p z₀), γ'.Homotopic γ ∧ ∀ t : unitInterval, γ' t ∉ singSet := by
  intro p singSet
  have := quotient_t2 Γ
  have hS_fin : singSet.Finite := (singularQuot_closed_and_finite Γ).2
  have hx₀_not_S : p z₀ ∉ singSet := by
    rintro ⟨w, hw, hwz⟩
    obtain ⟨g, hg⟩ := Quotient.exact hwz
    change g • z₀ = w at hg
    apply hw
    rw [Subgroup.eq_bot_iff_forall]
    intro γ₁ hγ₁
    have h1 : (g⁻¹ * γ₁ * g) ∈ MulAction.stabilizer Γ z₀ := by
      change (g⁻¹ * γ₁ * g) • z₀ = z₀
      rw [mul_smul, mul_smul, hg, show γ₁ • w = w from hγ₁, ← hg, inv_smul_smul]
    rw [hz₀, Subgroup.mem_bot] at h1
    calc γ₁ = g * (g⁻¹ * γ₁ * g) * g⁻¹ := by group
      _ = g * 1 * g⁻¹ := by rw [h1]
      _ = 1 := by group
  suffices ∀ T : Set (MulAction.orbitRel.Quotient Γ ℍ), T.Finite → T ⊆ singSet →
      ∃ γ' : Path (p z₀) (p z₀), γ'.Homotopic γ ∧ ∀ t : unitInterval, γ' t ∉ T by
    exact this singSet hS_fin subset_rfl
  intro T hT
  induction T, hT using Set.Finite.induction_on with
  | empty =>
    intro _
    exact ⟨γ, Path.Homotopic.refl γ, fun _ h ↦ h⟩
  | @insert x T hxT hT_fin ih =>
    intro hsub
    obtain ⟨γ₁, hγ₁_hom, hγ₁_avoid⟩ := ih (Set.subset_insert x T |>.trans hsub)
    have hxS : x ∈ singSet := hsub (Set.mem_insert x T)
    obtain ⟨z, _, rfl⟩ := hxS
    have hF_closed : IsClosed (insert (p z₀) T) := (hT_fin.insert (p z₀)).isClosed
    have hz_not_F : p z ∉ insert (p z₀) T := by
      rintro (heq | hTmem)
      · exact hx₀_not_S (heq ▸ hsub (Set.mem_insert (p z) T))
      · exact hxT hTmem
    obtain ⟨W, ρ, hρ, hW_open, hzW, hW_sub, φ, hφz⟩ :=
      local_disk_chart Γ z (insert (p z₀) T)ᶜ hF_closed.isOpen_compl hz_not_F
    have hx₀W : p z₀ ∉ W := fun h ↦ hW_sub h (Set.mem_insert (p z₀) T)
    obtain ⟨γ₂, hγ₂_hom, hγ₂_ne, hγ₂_mem⟩ :=
      avoid_single_point hρ hW_open hzW φ hφz hx₀W γ₁
    refine ⟨γ₂, hγ₂_hom.trans hγ₁_hom, fun t ht ↦ ?_⟩
    rcases ht with ht | htT
    · exact hγ₂_ne t ht
    · rcases hγ₂_mem t with hW | ⟨s, hs⟩
      · exact hW_sub hW (Set.mem_insert_of_mem (p z₀) htT)
      · rw [hs] at htT; exact hγ₁_avoid s htT

end PathAvoidance

/-! ### Armstrong's theorem for `ℍ / Γ` -/

section Armstrong

variable (Γ : Subgroup PSL(2, ℝ)) [DiscreteTopology Γ]

/-- The normal subgroup generated by torsion elements of `Γ`. -/
private abbrev torsionSubgroup (Γ : Subgroup PSL(2, ℝ)) : Subgroup Γ :=
  Subgroup.normalClosure {g : Γ | IsOfFinOrder g}

/-- The induced action of `Γ ⧸ N` on the intermediate quotient `ℍ / N`. -/
private noncomputable def quotientAction :
    MulAction (Γ ⧸ torsionSubgroup Γ) (MulAction.orbitRel.Quotient (torsionSubgroup Γ) ℍ) where
  smul := Quotient.lift₂
    (fun (g : Γ) (z : ℍ) ↦ Quotient.mk (MulAction.orbitRel (torsionSubgroup Γ) ℍ) (g • z))
    (fun g₁ z₁ g₂ z₂ hg hz ↦ by
      change QuotientGroup.leftRel (torsionSubgroup Γ) g₁ g₂ at hg
      rw [QuotientGroup.leftRel_apply] at hg
      obtain ⟨n, hn⟩ := hz
      change n.1 • z₂ = z₁ at hn
      apply Quotient.sound
      have hconj : g₁ * (g₁⁻¹ * g₂) * g₁⁻¹ ∈ torsionSubgroup Γ :=
        Subgroup.Normal.conj_mem inferInstance (g₁⁻¹ * g₂) hg g₁
      have hconj2 : g₂ * n.1 * g₂⁻¹ ∈ torsionSubgroup Γ :=
        Subgroup.Normal.conj_mem inferInstance n.1 n.2 g₂
      refine ⟨⟨(g₁ * (g₁⁻¹ * g₂) * g₁⁻¹)⁻¹ * (g₂ * n.1 * g₂⁻¹),
        (torsionSubgroup Γ).mul_mem ((torsionSubgroup Γ).inv_mem hconj) hconj2⟩, ?_⟩
      change ((g₁ * (g₁⁻¹ * g₂) * g₁⁻¹)⁻¹ * (g₂ * n.1 * g₂⁻¹)) • (g₂ • z₂) = g₁ • z₁
      rw [← hn, ← mul_smul, ← mul_smul]
      congr 1
      group)
  one_smul y := by
    induction y using Quotient.ind with | _ z =>
    change Quotient.mk _ ((1 : Γ) • z) = Quotient.mk _ z
    rw [one_smul]
  mul_smul g₁ g₂ y := by
    induction g₁ using QuotientGroup.induction_on with | H g₁ =>
    induction g₂ using QuotientGroup.induction_on with | H g₂ =>
    induction y using Quotient.ind with | _ z =>
    change Quotient.mk _ ((g₁ * g₂) • z) = Quotient.mk _ (g₁ • (g₂ • z))
    rw [mul_smul]

private lemma intermediate_isQuotientCoveringMap :
    letI := quotientAction Γ
    let q : MulAction.orbitRel.Quotient (torsionSubgroup Γ) ℍ → MulAction.orbitRel.Quotient Γ ℍ :=
      Quotient.lift (Quotient.mk (MulAction.orbitRel Γ ℍ))
        (fun _ _ ⟨n, hn⟩ ↦ Quotient.sound ⟨n.1, hn⟩)
    IsQuotientCoveringMap q (Γ ⧸ torsionSubgroup Γ) := by
  let := quotientAction Γ
  have := gamma_properlyDiscontinuous Γ
  let N := torsionSubgroup Γ
  let r : ℍ → MulAction.orbitRel.Quotient N ℍ := Quotient.mk _
  let p : ℍ → MulAction.orbitRel.Quotient Γ ℍ := Quotient.mk _
  let q : MulAction.orbitRel.Quotient N ℍ → MulAction.orbitRel.Quotient Γ ℍ :=
    Quotient.lift p (fun z₁ z₂ ⟨n, hn⟩ ↦ Quotient.sound ⟨n.1, hn⟩)
  have hqr : q ∘ r = p := rfl
  have hq_quot : Topology.IsQuotientMap q := by
    refine ⟨?_, fun x ↦ by induction x using Quotient.ind with | _ z => exact ⟨r z, rfl⟩⟩
    rw [Topology.isCoinducing_iff]
    intro s
    have hp_quot : Topology.IsQuotientMap p := isQuotientMap_quotient_mk'
    have hr_quot : Topology.IsQuotientMap r := isQuotientMap_quotient_mk'
    rw [← hr_quot.isOpen_preimage, ← Set.preimage_comp, hqr, hp_quot.isOpen_preimage]
  have hcont_smul : ContinuousConstSMul (Γ ⧸ N) (MulAction.orbitRel.Quotient N ℍ) := by
    constructor
    intro gq
    induction gq using QuotientGroup.induction_on with | H g =>
    have hr_quot : Topology.IsQuotientMap r := isQuotientMap_quotient_mk'
    rw [hr_quot.continuous_iff]
    exact continuous_quot_mk.comp (continuous_const_smul g)
  refine ⟨hq_quot, hcont_smul, ?_, ?_⟩
  · intro y₁ y₂
    induction y₁ using Quotient.ind with | _ z₁ =>
    induction y₂ using Quotient.ind with | _ z₂ =>
    constructor
    · intro heq
      obtain ⟨g, hg⟩ := Quotient.exact heq
      exact ⟨QuotientGroup.mk g, Quotient.sound ⟨1, by simpa using hg.symm⟩⟩
    · rintro ⟨gq, hg⟩
      induction gq using QuotientGroup.induction_on with | H g =>
      obtain ⟨n, hn⟩ := Quotient.exact hg
      change n.1 • z₁ = g • z₂ at hn
      exact Quotient.sound ⟨n.1⁻¹ * g, by dsimp only; rw [mul_smul, ← hn, inv_smul_smul]⟩
  · intro y
    induction y using Quotient.ind with | _ z =>
    obtain ⟨U, hU_open, hzU, hU_disj, _⟩ := exists_nhds_nonSingular_punctured Γ z
    have hV_open : IsOpen (r '' U) := MulAction.isOpenQuotientMap_quotientMk.isOpenMap U hU_open
    refine ⟨r '' U, hV_open.mem_nhds ⟨z, hzU, rfl⟩, ?_⟩
    intro gq hne
    induction gq using QuotientGroup.induction_on with | H g =>
    rcases hne with ⟨_, ⟨_, ⟨u₁, hu₁, rfl⟩, rfl⟩, ⟨u₂, hu₂, hu_eq⟩⟩
    obtain ⟨n, hn⟩ := Quotient.exact hu_eq
    change n.1 • (g • u₁) = u₂ at hn
    have hfix : (n.1 * g) • z = z :=
      hU_disj (n.1 * g) ⟨u₂, ⟨u₁, hu₁, by dsimp only; rwa [mul_smul]⟩, hu₂⟩
    have htor : IsOfFinOrder (n.1 * g) :=
      (gamma_isOfFinOrder_iff_exists_fixedPt Γ (n.1 * g)).mpr ⟨z, hfix⟩
    have hng_mem : n.1 * g ∈ N := Subgroup.subset_normalClosure htor
    have hg_mem : g ∈ N := by
      have : g = n.1⁻¹ * (n.1 * g) := by group
      rw [this]
      exact N.mul_mem (N.inv_mem n.2) hng_mem
    exact (QuotientGroup.eq_one_iff g).mpr hg_mem

private lemma topologicalPi1Equiv [CompactSpace (PSL(2, ℝ) ⧸ Γ)]
    (x : MulAction.orbitRel.Quotient Γ ℍ) :
    Nonempty (FundamentalGroup (MulAction.orbitRel.Quotient Γ ℍ) x ≃* Γ ⧸ torsionSubgroup Γ) := by
  have := gamma_properlyDiscontinuous Γ
  let N := torsionSubgroup Γ
  let X := MulAction.orbitRel.Quotient Γ ℍ
  let Y := MulAction.orbitRel.Quotient N ℍ
  let p : ℍ → X := Quotient.mk _
  let r : ℍ → Y := Quotient.mk _
  let q : Y → X := Quotient.lift p (fun z₁ z₂ ⟨n, hn⟩ ↦ Quotient.sound ⟨n.1, hn⟩)
  let := quotientAction Γ
  have hq : IsQuotientCoveringMap q (Γ ⧸ N) := intermediate_isQuotientCoveringMap Γ
  have hp_smul : ∀ (g : Γ) (z : ℍ), p (g • z) = p z :=
    fun g z ↦ Quotient.sound ⟨g, rfl⟩
  -- Pick a non-singular basepoint z₀ ∈ ℍ
  obtain ⟨z₀, hz₀_stab⟩ := exists_nonSingular_pt Γ
  let x₀ : X := p z₀
  let y₀ : Y := r z₀
  have hX_pc : PathConnectedSpace X := by
    refine ⟨⟨x₀⟩, fun a b ↦ ?_⟩
    induction a using Quotient.ind with | _ za =>
    induction b using Quotient.ind with | _ zb =>
    exact ⟨(PathConnectedSpace.somePath za zb).map continuous_quot_mk⟩
  -- It suffices to prove FundamentalGroup X x₀ ≃* (Γ ⧸ N)
  suffices h0 : Nonempty (FundamentalGroup X x₀ ≃* Γ ⧸ N) by
    rcases h0 with ⟨e⟩
    exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀).trans e⟩
  -- Monodromy hom Ψ : FundamentalGroup X x₀ →* (Γ ⧸ N)ᵐᵒᵖ
  let Ψ : FundamentalGroup X x₀ →* (Γ ⧸ N)ᵐᵒᵖ := hq.fundamentalGroupToMulOpposite ⟨y₀, rfl⟩
  -- Build Φ : Γᵐᵒᵖ →* FundamentalGroup X x₀
  let loopOf (g : Γ) : Path x₀ x₀ :=
    ((PathConnectedSpace.somePath z₀ (g • z₀)).map continuous_quot_mk).cast rfl (hp_smul g z₀).symm
  have hhom_proj : ∀ {g : Γ} (α : Path z₀ (g • z₀)) (β : Path x₀ x₀),
      (∀ t, p (α t) = β t) → (loopOf g).Homotopic β := by
    intro g α β hαβ
    rcases SimplyConnectedSpace.paths_homotopic (PathConnectedSpace.somePath z₀ (g • z₀)) α with ⟨H⟩
    exact ⟨{
      toFun := fun st ↦ p (H st)
      continuous_toFun := continuous_quot_mk.comp H.continuous
      map_zero_left := fun t ↦ congrArg p (H.apply_zero t)
      map_one_left := fun t ↦ (congrArg p (H.apply_one t)).trans (hαβ t)
      prop' := fun s t ht ↦ by
        rcases ht with rfl | rfl
        · exact congrArg p (H.prop s 0 (.inl rfl))
        · exact congrArg p (H.prop s 1 (.inr rfl)) }⟩
  let Φ_raw : Γᵐᵒᵖ →* FundamentalGroup X x₀ :=
    { toFun := fun g ↦ FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopOf g.unop))
      map_one' := by
        change Path.Homotopic.Quotient.mk (loopOf 1) = Path.Homotopic.Quotient.mk (Path.refl x₀)
        rw [Path.Homotopic.Quotient.eq]
        exact hhom_proj ((Path.refl z₀).cast rfl (one_smul Γ z₀)) (Path.refl x₀) (fun _ ↦ rfl)
      map_mul' := fun g₁ g₂ ↦ by
        rcases g₁ with ⟨g₁⟩; rcases g₂ with ⟨g₂⟩
        change Path.Homotopic.Quotient.mk (loopOf (g₂ * g₁)) =
          Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.mk (loopOf g₂))
            (Path.Homotopic.Quotient.mk (loopOf g₁))
        rw [← Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.eq]
        let α₁ : Path z₀ (g₂ • z₀) := PathConnectedSpace.somePath z₀ (g₂ • z₀)
        let α₂ : Path (g₂ • z₀) ((g₂ * g₁) • z₀) :=
          ((PathConnectedSpace.somePath z₀ (g₁ • z₀)).map (continuous_const_smul g₂)).cast
            rfl (mul_smul g₂ g₁ z₀)
        refine hhom_proj (α₁.trans α₂) ((loopOf g₂).trans (loopOf g₁)) (fun t ↦ ?_)
        rw [Path.trans_apply, Path.trans_apply]
        split_ifs
        · rfl
        · exact hp_smul g₂ _ }
  -- Torsion elements lie in ker(Φ_raw)
  have hker : ∀ g : Γ, g ∈ N → Φ_raw (MulOpposite.op g) = 1 := by
    let K : Subgroup Γ :=
      { carrier := {g : Γ | Φ_raw (MulOpposite.op g) = 1}
        mul_mem' := fun {a b} ha hb ↦ by
          change Φ_raw (MulOpposite.op (a * b)) = 1
          have : MulOpposite.op (a * b) = MulOpposite.op b * MulOpposite.op a := rfl
          rw [this, map_mul, hb, ha, mul_one]
        one_mem' := map_one Φ_raw
        inv_mem' := fun {a} ha ↦ by
          change Φ_raw (MulOpposite.op a⁻¹) = 1
          have : MulOpposite.op a⁻¹ = (MulOpposite.op a)⁻¹ := rfl
          rw [this, map_inv, ha, inv_one] }
    have hK_normal : K.Normal := by
      constructor
      intro a ha g
      change Φ_raw (MulOpposite.op (g * a * g⁻¹)) = 1
      have : MulOpposite.op (g * a * g⁻¹) =
          MulOpposite.op g⁻¹ * MulOpposite.op a * MulOpposite.op g := by
        simp [mul_assoc]
      rw [this, map_mul, map_mul, ha, mul_one, ← map_mul]
      change Φ_raw (MulOpposite.op (g * g⁻¹)) = 1
      rw [mul_inv_cancel]; exact map_one Φ_raw
    have hsub : N ≤ K := by
      refine Subgroup.normalClosure_le_normal ?_
      intro g hg
      obtain ⟨w, hw⟩ := (gamma_isOfFinOrder_iff_exists_fixedPt Γ g).mp hg
      change Path.Homotopic.Quotient.mk (loopOf g) = Path.Homotopic.Quotient.mk (Path.refl x₀)
      rw [Path.Homotopic.Quotient.eq]
      let α : Path z₀ w := PathConnectedSpace.somePath z₀ w
      let β : Path w (g • z₀) := ((α.map (continuous_const_smul g)).symm).cast hw.symm rfl
      let αp : Path x₀ (p w) := α.map continuous_quot_mk
      refine (hhom_proj (α.trans β) (αp.trans αp.symm) (fun t ↦ ?_)).trans
        ⟨(Path.Homotopy.reflTransSymm αp).symm⟩
      refine Eq.trans (congrArg p (Path.trans_apply α β t))
        (Eq.trans ?_ (Path.trans_apply αp αp.symm t).symm)
      split_ifs
      · rfl
      · exact hp_smul g _
    exact fun g hg ↦ hsub hg
  -- Descend Φ_raw to Φ : (Γ ⧸ N)ᵐᵒᵖ →* FundamentalGroup X x₀
  let Φ : (Γ ⧸ N)ᵐᵒᵖ →* FundamentalGroup X x₀ :=
    { toFun := fun gq ↦ QuotientGroup.lift N
        ({ toFun := fun g ↦ MulOpposite.op (Φ_raw (MulOpposite.op g))
           map_one' := by simp
           map_mul' := fun a b ↦ by
             change MulOpposite.op (Φ_raw (MulOpposite.op b * MulOpposite.op a)) = _
             rw [map_mul]; rfl } : Γ →* (FundamentalGroup X x₀)ᵐᵒᵖ)
        (fun g hg ↦ by
          change MulOpposite.op (Φ_raw (MulOpposite.op g)) = 1
          rw [hker g hg]; rfl) gq.unop |>.unop
      map_one' := by
        change (MulOpposite.op (Φ_raw (MulOpposite.op (1 : Γ)))).unop = 1
        simp
      map_mul' := fun a b ↦ by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩
        induction a using QuotientGroup.induction_on with | H a =>
        induction b using QuotientGroup.induction_on with | H b =>
        change Φ_raw (MulOpposite.op (b * a)) = Φ_raw (MulOpposite.op a) * Φ_raw (MulOpposite.op b)
        exact map_mul Φ_raw (MulOpposite.op a) (MulOpposite.op b) }
  -- Check Ψ ∘ Φ = id
  have hΨΦ : ∀ gq : (Γ ⧸ N)ᵐᵒᵖ, Ψ (Φ gq) = gq := by
    rintro ⟨gq⟩
    induction gq using QuotientGroup.induction_on with | H g =>
    refine (hq.fundamentalGroupToMulOpposite_apply_eq_Iff
      (e := ⟨y₀, rfl⟩) (g := MulOpposite.op (QuotientGroup.mk g))).mpr ?_
    let Γ_path : Path y₀ ((QuotientGroup.mk g : Γ ⧸ N) • y₀) :=
      (PathConnectedSpace.somePath z₀ (g • z₀)).map continuous_quot_mk
    have hmon := hq.isCoveringMap.monodromy_eq_of_map_eq
      (ex := ⟨y₀, rfl⟩) (ey := ⟨(QuotientGroup.mk g : Γ ⧸ N) • y₀, by
        change q (r (g • z₀)) = x₀; exact hp_smul g z₀⟩)
      (γ := Path.Homotopic.Quotient.mk (loopOf g)) (Γ := Path.Homotopic.Quotient.mk Γ_path)
      ((Path.Homotopic.Quotient.mk_map Γ_path ⟨q, hq.continuous⟩).symm.trans
        ((congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)).trans
          (Path.Homotopic.Quotient.mk_cast (loopOf g) _ _)))
    exact (congrArg Subtype.val hmon).symm
  -- Prove Φ is surjective using avoid_singular_set + covering map on X \ Σ
  have hΦ_surj : Function.Surjective Φ := by
    intro γ_cls
    induction γ_cls using Quotient.ind with | _ γ =>
    obtain ⟨γ', hγ'_hom, hγ'_avoid⟩ := avoid_singular_set Γ hz₀_stab γ
    let U_free : Set X := p '' {z : ℍ | MulAction.stabilizer Γ z = ⊥}
    have hcov_on : IsCoveringMapOn p U_free :=
      isCoveringMapOn_quotientMk_of_properlyDiscontinuousSMul
    have hγ'_in : ∀ t : unitInterval, γ' t ∈ U_free := by
      intro t
      have hnot := hγ'_avoid t
      obtain ⟨z, hz⟩ := Quotient.exists_rep (γ' t)
      refine ⟨z, ?_, hz⟩
      by_contra hne
      exact hnot ⟨z, hne, hz⟩
    let γ'_sub : C(unitInterval, U_free) :=
      ⟨fun t ↦ ⟨γ' t, hγ'_in t⟩, Continuous.subtype_mk γ'.continuous _⟩
    have hcov_sub : IsCoveringMap (U_free.restrictPreimage p) :=
      hcov_on.isCoveringMap_restrictPreimage
    have hz₀_pre : z₀ ∈ p ⁻¹' U_free := ⟨z₀, hz₀_stab, rfl⟩
    obtain ⟨Γ_lift, hΓ_lifts, hΓ_0⟩ :=
      hcov_sub.exists_path_lifts γ'_sub ⟨z₀, hz₀_pre⟩ (Subtype.ext γ'.source)
    let lift_path : Path z₀ (Γ_lift 1).1 :=
      { toFun := fun t ↦ (Γ_lift t).1
        continuous_toFun := continuous_subtype_val.comp Γ_lift.continuous
        source' := congrArg Subtype.val hΓ_0
        target' := rfl }
    have hlift_proj : ∀ t : unitInterval, p (lift_path t) = γ' t := fun t ↦
      congrArg Subtype.val (congrFun hΓ_lifts t)
    have hend : p (Γ_lift 1).1 = p z₀ := (hlift_proj 1).trans γ'.target
    obtain ⟨g, hg⟩ := Quotient.exact hend
    change g • z₀ = (Γ_lift 1).1 at hg
    refine ⟨MulOpposite.op (QuotientGroup.mk g), ?_⟩
    change Path.Homotopic.Quotient.mk (loopOf g) = Path.Homotopic.Quotient.mk γ
    rw [Path.Homotopic.Quotient.eq]
    exact (hhom_proj (lift_path.cast rfl hg) γ' hlift_proj).trans hγ'_hom
  have hΦ_inj : Function.Injective Φ := fun a b hab ↦ by
    have := congrArg Ψ hab
    rwa [hΨΦ, hΨΦ] at this
  exact ⟨(MulEquiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).symm.trans (mulOpInvEquiv (Γ ⧸ N))⟩

end Armstrong

end OMA.P_mo_406196

theorem OMA.solution : type_of% @OMA.S_mo_406196.main := by
  intro Γ _ _
  exact ⟨fun x ↦ OMA.P_mo_406196.topologicalPi1Equiv Γ x,
    fun z ↦ ⟨OMA.P_mo_406196.orbifoldPi1Equiv Γ z⟩⟩
