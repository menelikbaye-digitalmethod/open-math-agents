import OMAStatements.S_mo_503205

namespace OMA.S_mo_503205

open scoped Quaternion Manifold ContDiff InnerProductSpace
open Metric Set

/- Simple connectivity from stereographic projection. -/
section

open scoped unitInterval

private theorem homotopic_of_mem {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsSimplyConnected s) {x y : X} {p q : Path x y}
    (hp : ∀ t, p t ∈ s) (hq : ∀ t, q t ∈ s) : p.Homotopic q := by
  have hx : x ∈ s := by simpa using hp 0
  have hy : y ∈ s := by simpa using hp 1
  let liftPath (r : Path x y) (hr : ∀ t, r t ∈ s) : Path (⟨x, hx⟩ : s) ⟨y, hy⟩ :=
    { toFun := fun t => ⟨r t, hr t⟩
      continuous_toFun := r.continuous.subtype_mk _
      source' := Subtype.ext r.source
      target' := Subtype.ext r.target }
  let : SimplyConnectedSpace s := hs
  exact (SimplyConnectedSpace.paths_homotopic (liftPath p hp) (liftPath q hq)).map
    ⟨Subtype.val, continuous_subtype_val⟩

private theorem simplyConnected_of_open_cover {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] {s : Bool → Set X} (ho : ∀ i, IsOpen (s i))
    (hc : ∀ x, ∃ i, x ∈ s i) (hs : ∀ i, IsSimplyConnected (s i))
    (hi : IsPathConnected (s false ∩ s true)) : SimplyConnectedSpace X := by
  obtain ⟨b, hb⟩ := hi.nonempty
  have null_at_b (p : Path b b) : p.Homotopic (Path.refl b) := by
    have hcover : univ ⊆ ⋃ i, p ⁻¹' s i := fun t _ => mem_iUnion.mpr (hc (p t))
    obtain ⟨t, hzero, hmon, ⟨N, hN⟩, hseg⟩ :=
      exists_monotone_Icc_subset_open_cover_unitInterval
        (fun i => (ho i).preimage p.continuous) hcover
    have prefixPath (n : ℕ) (i : Bool) (hn : p (t n) ∈ s i) :
        ∃ q : Path (p (t 0)) (p (t n)),
          (∀ r, q r ∈ s i) ∧ (p.subpath (t 0) (t n)).Homotopic q := by
      induction n generalizing i with
      | zero =>
        exact ⟨Path.refl _, fun r => hn, by rw [Path.subpath_self]⟩
      | succ n ih =>
        obtain ⟨j, hj⟩ := hseg n
        have hle : t n ≤ t (n + 1) := hmon (Nat.le_succ n)
        obtain ⟨q, hq, hhom⟩ := ih j (hj ⟨le_rfl, hle⟩)
        let r := p.subpath (t n) (t (n + 1))
        have hr (w : I) : r w ∈ s j := by
          have hw : r w ∈ range r := ⟨w, rfl⟩
          rw [Path.range_subpath_of_le _ _ _ hle] at hw
          obtain ⟨v, hv, he⟩ := hw
          rw [← he]
          exact hj hv
        have hqr (w : I) : (q.trans r) w ∈ s j := by
          have hw : (q.trans r) w ∈ range (q.trans r) := ⟨w, rfl⟩
          rw [Path.trans_range] at hw
          rcases hw with ⟨v, he⟩ | ⟨v, he⟩
          · rw [← he]
            exact hq v
          · rw [← he]
            exact hr v
        have hprefix : (p.subpath (t 0) (t (n + 1))).Homotopic (q.trans r) :=
          (Path.Homotopic.symm ⟨Path.Homotopy.subpathTransSubpath p (t 0) (t n) (t (n + 1))⟩).trans
            (hhom.hcomp (Path.Homotopic.refl r))
        by_cases he : i = j
        · subst i
          exact ⟨q.trans r, hqr, hprefix⟩
        have hlast : p (t (n + 1)) ∈ s false ∩ s true := by
          have hj' : p (t (n + 1)) ∈ s j := hj ⟨hle, le_rfl⟩
          cases i <;> cases j <;> simp_all
        have hfirst : p (t 0) ∈ s false ∩ s true := by simpa [hzero] using hb
        obtain ⟨q', hq'⟩ := hi.joinedIn _ hfirst _ hlast
        have hmem (w : I) (k : Bool) : q' w ∈ s k := by
          cases k
          · exact (hq' w).1
          · exact (hq' w).2
        exact ⟨q', fun w => hmem w i,
          hprefix.trans (homotopic_of_mem (hs j) hqr (fun w => hmem w j))⟩
    have hEnd : t N = 1 := hN N le_rfl
    have hmem : p (t N) ∈ s false := by simpa [hEnd] using hb.1
    obtain ⟨q, hq, hhom⟩ := prefixPath N false hmem
    have h0 : b = p (t 0) := by simp [hzero]
    have h1 : b = p (t N) := by simp [hEnd]
    have hp := hhom.pathCast h0 h1
    have he : (p.subpath (t 0) (t N)).cast h0 h1 = p := by
      ext w
      change p.subpath (t 0) (t N) w = p w
      rw [hzero, hEnd, Path.subpath_zero_one]
      rfl
    rw [he] at hp
    exact hp.trans (homotopic_of_mem (hs false) hq (fun _ => hb.1))
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x p => ?_⟩
  let r := PathConnectedSpace.somePath b x
  let a := Path.Homotopic.Quotient.mk r
  let c := Path.Homotopic.Quotient.mk p
  have h : (a.trans c).trans a.symm = Path.Homotopic.Quotient.refl b :=
    Path.Homotopic.Quotient.eq.mpr (null_at_b ((r.trans p).trans r.symm))
  apply Path.Homotopic.Quotient.eq.mp
  change c = Path.Homotopic.Quotient.refl x
  have h' := congrArg (fun v => (a.symm.trans v).trans a) h
  calc
    c = a.symm.trans (a.trans (c.trans (a.symm.trans a))) := by
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
    _ = (a.symm.trans ((a.trans c).trans a.symm)).trans a := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = Path.Homotopic.Quotient.refl x := by simpa only [
      Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.symm_trans] using h'

open scoped InnerProductSpace
private abbrev QSphere := sphere (0 : ℍ) 1

private theorem quaternion_dim : Module.finrank ℝ ℍ = 4 :=
  Quaternion.linearIsometryEquivTuple.toLinearEquiv.finrank_eq.trans (finrank_euclideanSpace_fin)

private noncomputable def puncturedSphere (a : QSphere) :
    ({a}ᶜ : Set QSphere) ≃ₜ (ℝ ∙ (a : ℍ))ᗮ :=
  (stereographic (norm_eq_of_mem_sphere a)).toHomeomorphSourceTarget.trans (Homeomorph.Set.univ _)

private theorem sphere_compl_simplyConnected (a : QSphere) :
    IsSimplyConnected ({a}ᶜ : Set QSphere) := by
  let : ContractibleSpace ({a}ᶜ : Set QSphere) := (puncturedSphere a).contractibleSpace
  exact SimplyConnectedSpace.ofContractible _

private theorem sphere_compl_pair_pathConnected (a b : QSphere) (hab : a ≠ b) :
    IsPathConnected (({a}ᶜ : Set QSphere) ∩ {b}ᶜ) := by
  let : Fact (Module.finrank ℝ ℍ = 3 + 1) := ⟨quaternion_dim⟩
  let g := puncturedSphere a
  let b' : ({a}ᶜ : Set QSphere) := ⟨b, by simpa using hab.symm⟩
  have hr : 1 < Module.rank ℝ ↥(ℝ ∙ (a : ℍ))ᗮ := by
    have ha : (a : ℍ) ≠ 0 := ne_zero_of_mem_unit_sphere a
    have hdim := Submodule.finrank_orthogonal_span_singleton (𝕜 := ℝ) (n := 3) ha
    rw [← Module.finrank_eq_rank, hdim]
    norm_num
  have h := isPathConnected_compl_singleton_of_one_lt_rank hr (g b')
  let f : (ℝ ∙ (a : ℍ))ᗮ → QSphere := fun x => (g.symm x).1
  have hf : Continuous f := continuous_subtype_val.comp g.symm.continuous
  have himage : f '' {g b'}ᶜ = ({a}ᶜ : Set QSphere) ∩ {b}ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨(g.symm y).2, ?_⟩
      intro hy'
      have h : g.symm y = b' := Subtype.ext (mem_singleton_iff.mp hy')
      exact hy (mem_singleton_iff.mpr (g.symm_apply_eq.mp h))
    · rintro ⟨ha, hx⟩
      refine ⟨g ⟨x, ha⟩, ?_, congrArg Subtype.val (g.symm_apply_apply _)⟩
      intro he
      exact hx (mem_singleton_iff.mpr (congrArg Subtype.val (g.injective (mem_singleton_iff.mp he))))
  rw [← himage]
  exact h.image' hf.continuousOn

private theorem quaternionSphere_simplyConnected : SimplyConnectedSpace QSphere := by
  have hr : 1 < Module.rank ℝ ℍ := by
    rw [← Module.finrank_eq_rank, quaternion_dim]
    norm_num
  let : PathConnectedSpace QSphere :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hr 0 zero_le_one)
  let a : QSphere := ⟨1, by simp⟩
  have hne : a ≠ -a := by
    intro h
    have h' : (1 : ℍ) = -1 := congrArg Subtype.val h
    have h'' : (1 : ℝ) = -1 := congrArg (fun q : ℍ => q.re) h'
    norm_num at h''
  let s : Bool → Set QSphere := fun i => if i then {-a}ᶜ else {a}ᶜ
  apply simplyConnected_of_open_cover (s := s)
  · intro i
    cases i <;> exact isOpen_compl_singleton
  · intro x
    by_cases h : x = a
    · exact ⟨true, by simpa [s, h] using hne⟩
    · exact ⟨false, by simpa [s] using h⟩
  · intro i
    cases i
    · exact sphere_compl_simplyConnected a
    · exact sphere_compl_simplyConnected (-a)
  · exact sphere_compl_pair_pathConnected a (-a) hne

end


/- The smooth unit-quaternion group and its Lie algebra. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private instance : Fact (Module.finrank ℝ ℍ = 3 + 1) := ⟨quaternion_dim⟩

private theorem norm_eq_one (q : QSphere) : ‖(q : ℍ)‖ = 1 :=
  mem_sphere_zero_iff_norm.mp q.2

private theorem QSphere_normSq (q : QSphere) : Quaternion.normSq (q : ℍ) = 1 := by
  simp [Quaternion.normSq_eq_norm_mul_self, norm_eq_one q]

private theorem coe_one_QSphere : ((1 : QSphere) : ℍ) = 1 := rfl
private theorem coe_mul_QSphere (a b : QSphere) : ((a * b : QSphere) : ℍ) = a.1 * b.1 := rfl
private theorem coe_inv_QSphere (a : QSphere) : ((a⁻¹ : QSphere) : ℍ) = star a.1 := by
  rw [Metric.unitSphere.coe_inv, Quaternion.inv_def, QSphere_normSq, inv_one, one_smul]

private theorem coe_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ ((↑) : QSphere → ℍ) :=
  contMDiff_coe_sphere

private noncomputable def qStar : ℍ →L[ℝ] ℍ :=
  (show ℍ →ₗ[ℝ] ℍ from
    { toFun := star
      map_add' := star_add
      map_smul' := Quaternion.star_smul }).toContinuousLinearMap

private theorem qStar_apply (x : ℍ) : qStar x = star x := rfl

private instance : LieGroup (𝓡 3) ∞ QSphere where
  contMDiff_mul := by
    apply ContMDiff.codRestrict_sphere (f := fun p : QSphere × QSphere => p.1.1 * p.2.1)
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ)).contMDiff.comp
      ((coe_smooth.comp contMDiff_fst).prodMk_space (coe_smooth.comp contMDiff_snd))
  contMDiff_inv := by
    have hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ (fun q : QSphere => star q.1) :=
      qStar.contDiff.contMDiff.comp coe_smooth
    have hm (q : QSphere) : star q.1 ∈ sphere (0 : ℍ) 1 := by
      rw [← coe_inv_QSphere]
      exact (q⁻¹ : QSphere).2
    have he : (fun q : QSphere => q⁻¹) = Set.codRestrict _ _ hm :=
      funext (fun q => Subtype.ext (coe_inv_QSphere q))
    rw [he]
    exact hs.codRestrict_sphere hm

private instance : LieRing ℍ := LieRing.ofAssociativeRing

private instance : LieAlgebra ℝ ℍ := LieAlgebra.ofAssociativeAlgebra

private def imaginary : LieSubalgebra ℝ ℍ where
  carrier := {q | q.re = 0}
  zero_mem' := rfl
  add_mem' := by
    intro a b ha hb
    change a.re = 0 at ha
    change b.re = 0 at hb
    change (a + b).re = 0
    simp [ha, hb]
  smul_mem' := by
    intro r a ha
    change a.re = 0 at ha
    change (r • a).re = 0
    simp [Quaternion.re_smul, ha]
  lie_mem' := by
    intro a b ha hb
    change (a * b - b * a).re = 0
    simp only [Quaternion.re_sub, Quaternion.re_mul]
    ring

private abbrev Im := ↥imaginary

private theorem im_re (a : Im) : (a : ℍ).re = 0 := a.2

private def imCoords : Im ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun q := ![(q : ℍ).imI, (q : ℍ).imJ, (q : ℍ).imK]
  invFun x := ⟨⟨0, x 0, x 1, x 2⟩, rfl⟩
  left_inv q := Subtype.ext (by
    apply Quaternion.ext <;> simp [im_re])
  right_inv x := by ext j; fin_cases j <;> rfl
  map_add' x y := by ext j; fin_cases j <;> rfl
  map_smul' a x := by ext j; fin_cases j <;> rfl

private def qI : ℍ := ⟨0, 1, 0, 0⟩
private def qJ : ℍ := ⟨0, 0, 1, 0⟩
private def qK : ℍ := ⟨0, 0, 0, 1⟩
private def imI : Im := ⟨qI, rfl⟩
private def imJ : Im := ⟨qJ, rfl⟩
private def imK : Im := ⟨qK, rfl⟩

private noncomputable def imBasis : Module.Basis (Fin 3) ℝ Im :=
  (Pi.basisFun ℝ (Fin 3)).map imCoords.symm

private theorem imBasis_zero : imBasis 0 = imI := by
  simp [imBasis]
  apply imCoords.injective
  ext j
  fin_cases j <;> simp [imI, imCoords, qI]

private theorem imBasis_one : imBasis 1 = imJ := by
  simp [imBasis]
  apply imCoords.injective
  ext j
  fin_cases j <;> simp [imJ, imCoords, qJ]

private theorem imBasis_two : imBasis 2 = imK := by
  simp [imBasis]
  apply imCoords.injective
  ext j
  fin_cases j <;> simp [imK, imCoords, qK]

private theorem imBasis_repr (x : Im) (j : Fin 3) : imBasis.repr x j = imCoords x j := by
  simp [imBasis]

private theorem im_bracket (x y : Im) : ((⁅x, y⁆ : Im) : ℍ) = x.1 * y.1 - y.1 * x.1 := rfl

private theorem killing_im_apply (x : Im) :
    killingForm ℝ Im x x =
      -8 * (x.1.imI ^ 2 + x.1.imJ ^ 2 + x.1.imK ^ 2) := by
  rw [killingForm_apply_apply, LinearMap.trace_eq_matrix_trace ℝ imBasis]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_three, LinearMap.toMatrix_apply,
    LinearMap.comp_apply, LieAlgebra.ad_apply, imBasis_repr, imBasis_zero, imBasis_one, imBasis_two]
  change (((⁅x, ⁅x, imI⁆⁆ : Im) : ℍ).imI + ((⁅x, ⁅x, imJ⁆⁆ : Im) : ℍ).imJ +
    ((⁅x, ⁅x, imK⁆⁆ : Im) : ℍ).imK) = _
  simp only [im_bracket, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_sub, Quaternion.re_mul,
    im_re]
  norm_num [imI, imJ, imK, qI, qJ, qK, Quaternion.imI_mul, Quaternion.imJ_mul,
    Quaternion.imK_mul, Quaternion.re_mul, im_re]
  ring

private theorem imCoordinates_pos (x : Im) (hx : x ≠ 0) :
    0 < x.1.imI ^ 2 + x.1.imJ ^ 2 + x.1.imK ^ 2 := by
  have h : (x : ℍ) ≠ 0 := fun h => hx (Subtype.ext h)
  have hp : 0 < Quaternion.normSq (x : ℍ) :=
    lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm (Quaternion.normSq_ne_zero.mpr h))
  simpa [Quaternion.normSq_def', im_re] using hp

private theorem killing_im_neg (x : Im) (hx : x ≠ 0) : killingForm ℝ Im x x < 0 := by
  rw [killing_im_apply]
  exact mul_neg_of_neg_of_pos (by norm_num) (imCoordinates_pos x hx)


private noncomputable def incDer : E3 →L[ℝ] ℍ :=
  mfderiv (𝓡 3) 𝓘(ℝ, ℍ) ((↑) : QSphere → ℍ) 1

private theorem incDer_eq_mvfderiv :
    incDer = mvfderiv (𝓡 3) ((↑) : QSphere → ℍ) (1 : QSphere) := by
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ) ((↑) : QSphere → ℍ) 1 :=
    coe_smooth.mdifferentiableAt (by simp)
  exact hm.mfderiv.trans hm.mvfderiv.symm

private theorem incDer_injective : Function.Injective incDer := by
  rw [incDer_eq_mvfderiv]
  exact injective_mvfderiv_subtypeVal_sphere (n := 3) (1 : QSphere)

private theorem mem_incDer_range (x : ℍ) : x ∈ incDer.range ↔ x.re = 0 := by
  have hRange : incDer.range = (ℝ ∙ (1 : ℍ))ᗮ := by
    calc
      incDer.range = (mvfderiv (𝓡 3) ((↑) : QSphere → ℍ) (1 : QSphere)).range :=
        congrArg (fun f : E3 →L[ℝ] ℍ => f.range) incDer_eq_mvfderiv
      _ = (ℝ ∙ (1 : ℍ))ᗮ := range_mvfderiv_subtypeVal (n := 3) (1 : QSphere)
  rw [hRange, Submodule.mem_orthogonal_singleton_iff_inner_left]
  simp [Quaternion.inner_def]

private noncomputable def tangentToIm : E3 →ₗ[ℝ] Im where
  toFun v := ⟨incDer v, (mem_incDer_range _).mp ⟨v, rfl⟩⟩
  map_add' x y := Subtype.ext (map_add incDer x y)
  map_smul' a x := Subtype.ext (map_smul incDer a x)

private noncomputable def tangentOfIm : Im ≃ₗ[ℝ] E3 :=
  (LinearEquiv.ofBijective tangentToIm
    ⟨fun _ _ h => incDer_injective (congrArg Subtype.val h),
      fun x => by
        obtain ⟨v, hv⟩ := (mem_incDer_range x.1).mpr x.2
        exact ⟨v, Subtype.ext hv⟩⟩).symm

private theorem incDer_tangentOfIm (x : Im) : incDer (tangentOfIm x) = x.1 :=
  congrArg Subtype.val (tangentOfIm.symm_apply_apply x)

private noncomputable def projectTangent : ℍ →L[ℝ] E3 :=
  incDer.toLinearMap.leftInverse.toContinuousLinearMap

private theorem projectTangent_apply (v : E3) : projectTangent (incDer v) = v :=
  incDer.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr incDer_injective) v

private theorem smooth_conj (g : QSphere) :
    ContMDiff (𝓡 3) (𝓡 3) ∞ (MulAut.conj g) := by
  rw [show (MulAut.conj g : QSphere → QSphere) = fun q => g * q * g⁻¹ from
    funext (MulAut.conj_apply g)]
  exact (contMDiff_const.mul contMDiff_id).mul contMDiff_const

private noncomputable def ambientConj (g : QSphere) : ℍ →L[ℝ] ℍ :=
  ((ContinuousLinearMap.mul ℝ ℍ).flip (star g.1)).comp ((ContinuousLinearMap.mul ℝ ℍ) g.1)

private noncomputable def groupAd (g : QSphere) : E3 →L[ℝ] E3 :=
  mfderiv (𝓡 3) (𝓡 3) (MulAut.conj g) 1

private theorem incDer_groupAd (g : QSphere) (v : E3) :
    incDer (groupAd g v) = ambientConj g (incDer v) := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ ((↑) : QSphere → ℍ) := coe_smooth
  have hf := mfderiv_comp_apply_of_eq (x := (1 : QSphere))
    (I := 𝓡 3) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℍ))
    (hc.mdifferentiableAt (by simp)) ((smooth_conj g).mdifferentiableAt (by simp))
    ((MulAut.conj g).map_one) v
  have he : ((↑) : QSphere → ℍ) ∘ MulAut.conj g =
      ambientConj g ∘ ((↑) : QSphere → ℍ) := by
    funext q
    change ((MulAut.conj g q : QSphere) : ℍ) = _
    rw [MulAut.conj_apply, coe_mul_QSphere, coe_mul_QSphere, coe_inv_QSphere]
    rfl
  rw [he] at hf
  have hg := mfderiv_comp_apply (x := (1 : QSphere)) (I := 𝓡 3)
      (I' := 𝓘(ℝ, ℍ)) (I'' := 𝓘(ℝ, ℍ))
      ((ambientConj g).contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
      (hc.mdifferentiableAt (by simp)) v
  rw [mfderiv_eq_fderiv, (ambientConj g).fderiv] at hg
  exact hf.symm.trans hg

private theorem ambientConj_apply (g : QSphere) (x : ℍ) :
    ambientConj g x = g.1 * x * star g.1 := rfl

private theorem star_im (x : Im) : star (x : ℍ) = -(x : ℍ) := by
  apply Quaternion.ext
  · simp [im_re]
  · simp
  · simp
  · simp

private theorem smooth_groupAd (v : E3) :
    ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ (fun g => groupAd g v) := by
  let P : ℍ → ℍ := fun q => q * incDer v * qStar q
  have hP : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ) ∞ (P ∘ ((↑) : QSphere → ℍ)) :=
    ((contDiff_id.mul contDiff_const).mul qStar.contDiff).contMDiff.comp coe_smooth
  have h : (fun g : QSphere => groupAd g v) = projectTangent ∘ P ∘ ((↑) : QSphere → ℍ) := by
    funext g
    change groupAd g v = projectTangent (P g.1)
    rw [show P g.1 = ambientConj g (incDer v) from rfl, ← incDer_groupAd]
    exact (projectTangent_apply _).symm
  rw [h]
  exact projectTangent.contDiff.contMDiff.comp hP

private theorem derivative_of_ad (x y : Im) :
    mfderiv (𝓡 3) 𝓘(ℝ, E3) (fun g => groupAd g (tangentOfIm y)) 1 (tangentOfIm x) =
      tangentOfIm ⁅x, y⁆ := by
  let F : QSphere → E3 := fun g => groupAd g (tangentOfIm y)
  let P : ℍ → ℍ := fun q => q * y.1 * qStar q
  have hP := ((hasFDerivAt_id (1 : ℍ)).mul_const' y.1).mul'
    (qStar.hasFDerivAt (x := (1 : ℍ)))
  change HasFDerivAt P _ 1 at hP
  have hFP : (incDer ∘ F) = P ∘ ((↑) : QSphere → ℍ) := by
    funext g
    change incDer (groupAd g (tangentOfIm y)) = g.1 * y.1 * qStar g.1
    rw [incDer_groupAd, incDer_tangentOfIm, ambientConj_apply, qStar_apply]
  have hFs : ContMDiff (𝓡 3) 𝓘(ℝ, E3) ∞ F := smooth_groupAd (tangentOfIm y)
  have hd := mfderiv_comp_apply (x := (1 : QSphere))
    (I := 𝓡 3) (I' := 𝓘(ℝ, E3)) (I'' := 𝓘(ℝ, ℍ))
    (incDer.contDiff.contMDiff.mdifferentiableAt (n := ∞) (by simp))
    (hFs.mdifferentiableAt (by simp)) (tangentOfIm x)
  rw [hFP, mfderiv_eq_fderiv, incDer.fderiv] at hd
  have hchain := mfderiv_comp_apply (x := (1 : QSphere))
    (I := 𝓡 3) (I' := 𝓘(ℝ, ℍ)) (I'' := 𝓘(ℝ, ℍ))
    (show MDifferentiableAt 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) P (↑(1 : QSphere)) from
      hP.differentiableAt.mdifferentiableAt)
    (coe_smooth.mdifferentiableAt (by simp)) (tangentOfIm x)
  have hpol : mfderiv 𝓘(ℝ, ℍ) 𝓘(ℝ, ℍ) P (↑(1 : QSphere))
      (incDer (tangentOfIm x)) = incDer (tangentOfIm ⁅x, y⁆) := by
    rw [mfderiv_eq_fderiv, coe_one_QSphere, hP.fderiv, incDer_tangentOfIm]
    simp only [id_eq, one_mul]
    change y.1 * qStar x.1 + x.1 * y.1 * qStar 1 = _
    rw [qStar_apply, star_im, qStar_apply, star_one, mul_one,
      incDer_tangentOfIm, im_bracket, mul_neg, sub_eq_add_neg, add_comm]
  apply incDer_injective
  exact hd.symm.trans (hchain.trans hpol)

/- Conjugation by the first imaginary unit. -/
private theorem norm_qI : ‖qI‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  norm_num [qI]

private theorem norm_qJ : ‖qJ‖ = 1 := by
  rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def']
  norm_num [qJ]

private def sphereI : QSphere := ⟨qI, mem_sphere_zero_iff_norm.mpr norm_qI⟩
private def sphereJ : QSphere := ⟨qJ, mem_sphere_zero_iff_norm.mpr norm_qJ⟩

private noncomputable def sphereTheta : QSphere ≃* QSphere := MulAut.conj sphereI

private theorem qI_conj (q : ℍ) :
    ambientConj sphereI q = ⟨q.re, q.imI, -q.imJ, -q.imK⟩ := by
  change qI * q * star qI = _
  have hs : star qI = -qI := star_im imI
  rw [hs]
  apply Quaternion.ext
  · change (qI * q * -qI).re = q.re
    simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    norm_num [qI]
  · change (qI * q * -qI).imI = q.imI
    simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    norm_num [qI]
  · change (qI * q * -qI).imJ = -q.imJ
    simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    norm_num [qI]
  · change (qI * q * -qI).imK = -q.imK
    simp only [Quaternion.re_mul, Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg,
      Quaternion.imK_neg, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    norm_num [qI]

private theorem ambientConj_mul (g : QSphere) (x y : ℍ) :
    ambientConj g (x * y) = ambientConj g x * ambientConj g y := by
  have h : star g.1 * g.1 = 1 := by
    rw [Quaternion.star_mul_self, QSphere_normSq]
    rfl
  simp only [ambientConj_apply]
  calc
    g.1 * (x * y) * star g.1 = (g.1 * x) * (star g.1 * g.1) * y * star g.1 := by
      rw [h, mul_one, mul_assoc g.1 x y]
    _ = _ := by simp only [mul_assoc]

private def reflectIm (q : Im) : Im := ⟨⟨0, q.1.imI, -q.1.imJ, -q.1.imK⟩, rfl⟩

private theorem reflectIm_involutive (q : Im) : reflectIm (reflectIm q) = q := by
  apply Subtype.ext
  apply Quaternion.ext <;> simp [reflectIm, im_re]

private theorem reflectIm_coe (x : Im) : (reflectIm x : ℍ) = ambientConj sphereI x.1 := by
  rw [qI_conj]
  apply Quaternion.ext
  · exact (im_re x).symm
  · rfl
  · rfl
  · rfl

private def imTheta : Im ≃ₗ⁅ℝ⁆ Im where
  toFun := reflectIm
  invFun := reflectIm
  left_inv := reflectIm_involutive
  right_inv := reflectIm_involutive
  map_add' x y := by
    apply Subtype.ext
    change (reflectIm (x + y) : ℍ) = (reflectIm x : ℍ) + (reflectIm y : ℍ)
    simp only [reflectIm_coe]
    exact map_add (ambientConj sphereI) x.1 y.1
  map_smul' r x := by
    apply Subtype.ext
    change (reflectIm (r • x) : ℍ) = r • (reflectIm x : ℍ)
    simp only [reflectIm_coe]
    exact map_smul (ambientConj sphereI) r x.1
  map_lie' {x y} := by
    apply Subtype.ext
    simp only [im_bracket, reflectIm_coe, map_sub, ambientConj_mul]

private theorem reflect_fixed_iff (x : Im) : imTheta x = x ↔ x.1.imJ = 0 ∧ x.1.imK = 0 := by
  constructor
  · intro h
    have hj := congrArg (fun p : Im => p.1.imJ) h
    have hk := congrArg (fun p : Im => p.1.imK) h
    change -x.1.imJ = x.1.imJ at hj
    change -x.1.imK = x.1.imK at hk
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hj, hk⟩
    change reflectIm x = x
    apply Subtype.ext
    apply Quaternion.ext <;> simp [reflectIm, im_re, hj, hk]

private theorem imTheta_effective (J : LieIdeal ℝ Im)
    (hJ : ∀ x ∈ J, imTheta x = x) : J = ⊥ := by
  apply J.eq_bot_iff.mpr
  intro x hx
  obtain ⟨hj, hk⟩ := (reflect_fixed_iff x).mp (hJ x hx)
  have hi := ((reflect_fixed_iff _).mp (hJ _ (J.lie_mem (x := imJ) hx))).2
  change ((⁅imJ, x⁆ : Im) : ℍ).imK = 0 at hi
  have hbr : ((⁅imJ, x⁆ : Im) : ℍ).imK = -(2 * x.1.imI) := by
    change (qJ * x.1 - x.1 * qJ).imK = _
    simp only [Quaternion.imK_sub, Quaternion.imK_mul]
    norm_num [qJ]
    ring
  rw [hbr] at hi
  apply Subtype.ext
  apply Quaternion.ext
  · simpa using im_re x
  · change x.1.imI = (0 : ℝ)
    linarith
  · simpa using hj
  · simpa using hk

private theorem sphereTheta_coe (q : QSphere) :
    ((sphereTheta q : QSphere) : ℍ) = ⟨q.1.re, q.1.imI, -q.1.imJ, -q.1.imK⟩ := by
  rw [sphereTheta, MulAut.conj_apply, coe_mul_QSphere, coe_mul_QSphere, coe_inv_QSphere]
  exact qI_conj _

private theorem sphereTheta_involutive : Function.Involutive sphereTheta := by
  intro x
  apply Subtype.ext
  rw [sphereTheta_coe, sphereTheta_coe]
  apply Quaternion.ext <;> simp

private theorem sphereTheta_derivative (x : Im) :
    mfderiv (𝓡 3) (𝓡 3) sphereTheta 1 (tangentOfIm x) = tangentOfIm (imTheta x) := by
  apply incDer_injective
  change incDer (groupAd sphereI (tangentOfIm x)) = incDer (tangentOfIm (imTheta x))
  rw [incDer_groupAd, incDer_tangentOfIm, incDer_tangentOfIm]
  exact (reflectIm_coe x).symm

private theorem minus_one_center : -(1 : QSphere) ∈ Subgroup.center QSphere := by
  rw [Subgroup.mem_center_iff]
  intro g
  apply Subtype.ext
  change g.1 * -(1 : ℍ) = -(1 : ℍ) * g.1
  simp

private theorem sphereJ_not_fixed : sphereTheta sphereJ ≠ sphereJ := by
  intro h
  have hr := congrArg (fun q : QSphere => q.1.imJ) h
  rw [show (sphereTheta sphereJ).1.imJ = -1 from
    congrArg (fun q : ℍ => q.imJ) (sphereTheta_coe sphereJ)] at hr
  change -(1 : ℝ) = 1 at hr
  norm_num at hr

private theorem sphereJ_central_difference :
    sphereJ⁻¹ * sphereTheta sphereJ ∈ Subgroup.center QSphere := by
  have h : sphereTheta sphereJ = -sphereJ := by
    apply Subtype.ext
    rw [sphereTheta_coe, coe_neg_sphere]
    apply Quaternion.ext
    · change (0 : ℝ) = -0
      simp
    · change (0 : ℝ) = -0
      simp
    · rfl
    · rfl
  have hd : sphereJ⁻¹ * (-sphereJ) = -(1 : QSphere) := by
    apply Subtype.ext
    change ((sphereJ : ℍ)⁻¹ * -(sphereJ : ℍ)) = -(1 : ℍ)
    rw [mul_neg, inv_mul_cancel₀ (ne_zero_of_mem_unit_sphere sphereJ)]
  rw [h, hd]
  exact minus_one_center

private theorem sphereTheta_fixes_center (z : QSphere) (hz : z ∈ Subgroup.center QSphere) :
    sphereTheta z = z := by
  rw [sphereTheta, MulAut.conj_apply, Subgroup.mem_center_iff.mp hz sphereI, mul_assoc,
    mul_inv_cancel, mul_one]
/- The product group and the involution that exchanges its factors. -/
private instance : SimplyConnectedSpace QSphere := quaternionSphere_simplyConnected

private instance : SimplyConnectedSpace (QSphere × QSphere) := by
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨inferInstance, fun x p => ?_⟩
  obtain ⟨H₁⟩ := SimplyConnectedSpace.paths_homotopic
    (p.map continuous_fst) (Path.refl x.1)
  obtain ⟨H₂⟩ := SimplyConnectedSpace.paths_homotopic
    (p.map continuous_snd) (Path.refl x.2)
  exact ⟨{
    toFun := fun t => (H₁ t, H₂ t)
    continuous_toFun := H₁.continuous.prodMk H₂.continuous
    map_zero_left := fun t => Prod.ext (H₁.apply_zero t) (H₂.apply_zero t)
    map_one_left := fun t => Prod.ext (H₁.apply_one t) (H₂.apply_one t)
    prop' := fun t s hs => Prod.ext (H₁.eq_fst t hs) (H₂.eq_fst t hs) }⟩

private noncomputable def sphereIdentification :
    LieAlgebraIdentification (𝓡 3) imTheta sphereTheta where
  tangent := tangentOfIm
  bracket x y := (derivative_of_ad x y).symm
  involution := sphereTheta_derivative

private theorem sphere_cosets_failure : centralCosets sphereTheta ≠ kZ sphereTheta := by
  intro h
  have hm : sphereJ ∈ centralCosets sphereTheta := by
    rw [h]
    exact sphereJ_central_difference
  obtain ⟨z, hz, k, hk, he⟩ := hm
  have hk' : sphereTheta k = k := hk
  apply sphereJ_not_fixed
  rw [he, map_mul, sphereTheta_fixes_center z hz, hk']


end OMA.S_mo_503205

open OMA.S_mo_503205
open scoped Manifold

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_503205.main) := by
  intro h
  have hp := h E3 E3 (𝓡 3) QSphere Im imTheta sphereTheta reflectIm_involutive
    killing_im_neg imTheta_effective sphereTheta_involutive (smooth_conj sphereI)
    ⟨sphereIdentification⟩
  exact sphere_cosets_failure hp.1
