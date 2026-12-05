import OMAStatements.S_mo_203584

open Complex ContinuousLinearMap
open scoped InnerProductSpace ComplexOrder

private lemma backward_dir
    {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ρ : G →* (H ≃ₗᵢ[ℝ] H))
    (hscal : ∀ T : H →L[ℝ] H, (∀ g : G, ∀ x : H, T (ρ g x) = ρ g (T x)) →
      ∃ c : ℝ, T = c • ContinuousLinearMap.id ℝ H) :
    ∀ W : Submodule ℝ (H × H), IsClosed (W : Set (H × H)) →
      (∀ p ∈ W, (-p.2, p.1) ∈ W) →
      (∀ g : G, ∀ p ∈ W, (ρ g p.1, ρ g p.2) ∈ W) →
      W = ⊥ ∨ W = ⊤ := by
  intro W hW_closed hW_J hW_G
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · left
    ext ⟨x, y⟩
    simp only [Submodule.mem_bot, Prod.ext_iff, Subsingleton.elim x 0, Subsingleton.elim y 0]
    exact iff_of_true W.zero_mem ⟨rfl, rfl⟩
  let E := WithLp 2 (H × H)
  let eLp : (H × H) ≃ₗ[ℝ] E := (WithLp.linearEquiv 2 ℝ (H × H)).symm
  let W' : Submodule ℝ E := W.map eLp.toLinearMap
  have hW'_closed : IsClosed (W' : Set E) := by
    have hpre : (W' : Set E) = (WithLp.equiv 2 (H × H)) ⁻¹' (W : Set (H × H)) := by
      ext p
      simp only [SetLike.mem_coe, Set.mem_preimage]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hp
        exact ⟨WithLp.equiv 2 (H × H) p, hp, rfl⟩
    rw [hpre]
    exact hW_closed.preimage (WithLp.prod_continuous_ofLp 2 H H)
  have : CompleteSpace W' := hW'_closed.completeSpace_coe
  let P : E →L[ℝ] E := W'.starProjection
  have lp_eq : ∀ {p q : E}, p.fst = q.fst → p.snd = q.snd → p = q := by
    intro p q h1 h2
    exact (WithLp.equiv 2 (H × H)).injective (Prod.ext h1 h2)
  let J_lp : E ≃ₗᵢ[ℝ] E :=
    { toFun := fun p => WithLp.toLp 2 (-p.snd, p.fst)
      invFun := fun p => WithLp.toLp 2 (p.snd, -p.fst)
      left_inv := fun p => lp_eq (by simp) (by simp)
      right_inv := fun p => lp_eq (by simp) (by simp)
      map_add' := fun p q => lp_eq
        (by change -(p.snd + q.snd) = -p.snd + -q.snd; rw [neg_add])
        (by change p.fst + q.fst = p.fst + q.fst; rfl)
      map_smul' := fun r p => lp_eq
        (by change -(r • p.snd) = r • (-p.snd); rw [smul_neg])
        (by change r • p.fst = r • p.fst; rfl)
      norm_map' := fun p => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖-p.snd‖ ^ 2 + ‖p.fst‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
        rw [norm_neg, add_comm] }
  let U_lp : G → E ≃ₗᵢ[ℝ] E := fun g =>
    { toFun := fun p => WithLp.toLp 2 (ρ g p.fst, ρ g p.snd)
      invFun := fun p => WithLp.toLp 2 ((ρ g).symm p.fst, (ρ g).symm p.snd)
      left_inv := fun p => lp_eq (by simp) (by simp)
      right_inv := fun p => lp_eq (by simp) (by simp)
      map_add' := fun p q => lp_eq
        (by change ρ g (p.fst + q.fst) = ρ g p.fst + ρ g q.fst; exact map_add _ _ _)
        (by change ρ g (p.snd + q.snd) = ρ g p.snd + ρ g q.snd; exact map_add _ _ _)
      map_smul' := fun r p => lp_eq
        (by change ρ g (r • p.fst) = r • ρ g p.fst; exact map_smul _ _ _)
        (by change ρ g (r • p.snd) = r • ρ g p.snd; exact map_smul _ _ _)
      norm_map' := fun p => by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖ρ g p.fst‖ ^ 2 + ‖ρ g p.snd‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd‖ ^ 2
        rw [(ρ g).norm_map, (ρ g).norm_map] }
  have iso_comm_P : ∀ (U : E ≃ₗᵢ[ℝ] E), (∀ w ∈ W', U w ∈ W') →
      (∀ w ∈ W', U.symm w ∈ W') → ∀ p : E, U (P p) = P (U p) := by
    intro U hU hU_symm p
    refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
      (hU _ (W'.starProjection_apply_mem p)) fun w hw => ?_).symm
    have hinner : ⟪U p - U (P p), w⟫_ℝ = ⟪p - P p, U.symm w⟫_ℝ := by
      rw [← U.symm.inner_map_map]
      simp [map_sub]
    rw [hinner]
    exact W'.starProjection_inner_eq_zero p (U.symm w) (hU_symm w hw)
  have hPJ : ∀ p : E, J_lp (P p) = P (J_lp p) := by
    refine iso_comm_P J_lp ?_ ?_
    · rintro w ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨(-y, x), hW_J (x, y) hxy, rfl⟩
    · rintro w ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨(y, -x), by simpa using W.neg_mem (hW_J (x, y) hxy), rfl⟩
  have hPU : ∀ g : G, ∀ p : E, U_lp g (P p) = P (U_lp g p) := fun g => by
    refine iso_comm_P (U_lp g) ?_ ?_
    · rintro w ⟨⟨x, y⟩, hxy, rfl⟩
      exact ⟨(ρ g x, ρ g y), hW_G g (x, y) hxy, rfl⟩
    · rintro w ⟨⟨x, y⟩, hxy, rfl⟩
      have hinv : (ρ g⁻¹ x, ρ g⁻¹ y) ∈ W := hW_G g⁻¹ (x, y) hxy
      change WithLp.toLp 2 ((ρ g).symm x, (ρ g).symm y) ∈ W'
      have hsym : ((ρ g).symm x, (ρ g).symm y) = (ρ g⁻¹ x, ρ g⁻¹ y) := by simp [map_inv]
      rw [hsym]
      exact ⟨(ρ g⁻¹ x, ρ g⁻¹ y), hinv, rfl⟩
  let ι₁ : H →L[ℝ] E :=
    { toFun := fun x => WithLp.toLp 2 (x, 0)
      map_add' := fun x y => lp_eq (by change x + y = x + y; rfl)
        (by change (0 : H) = 0 + 0; rw [add_zero])
      map_smul' := fun r x => lp_eq (by change r • x = r • x; rfl)
        (by change (0 : H) = r • 0; rw [smul_zero])
      cont := (WithLp.prod_continuous_toLp 2 H H).comp
        (continuous_id.prodMk continuous_const) }
  let π₁ : E →L[ℝ] H := WithLp.fstL 2 ℝ H H
  let π₂ : E →L[ℝ] H := WithLp.sndL 2 ℝ H H
  let A : H →L[ℝ] H := π₁.comp (P.comp ι₁)
  let B : H →L[ℝ] H := π₂.comp (P.comp ι₁)
  have hA_comm : ∀ g : G, ∀ x : H, A (ρ g x) = ρ g (A x) := by
    intro g x
    have h1 : ι₁ (ρ g x) = U_lp g (ι₁ x) := lp_eq (by simp [ι₁, U_lp]) (by simp [ι₁, U_lp])
    calc
      A (ρ g x) = (P (U_lp g (ι₁ x))).fst := by
        change (P (ι₁ (ρ g x))).fst = (P (U_lp g (ι₁ x))).fst
        rw [h1]
      _ = (U_lp g (P (ι₁ x))).fst := by rw [hPU g (ι₁ x)]
      _ = ρ g (A x) := rfl
  have hB_comm : ∀ g : G, ∀ x : H, B (ρ g x) = ρ g (B x) := by
    intro g x
    have h1 : ι₁ (ρ g x) = U_lp g (ι₁ x) := lp_eq (by simp [ι₁, U_lp]) (by simp [ι₁, U_lp])
    calc
      B (ρ g x) = (P (U_lp g (ι₁ x))).snd := by
        change (P (ι₁ (ρ g x))).snd = (P (U_lp g (ι₁ x))).snd
        rw [h1]
      _ = (U_lp g (P (ι₁ x))).snd := by rw [hPU g (ι₁ x)]
      _ = ρ g (B x) := rfl
  obtain ⟨a, ha⟩ := hscal A hA_comm
  obtain ⟨b, hb⟩ := hscal B hB_comm
  have hP_fst : ∀ x : H, P (ι₁ x) = WithLp.toLp 2 (a • x, b • x) := by
    intro x
    apply lp_eq
    · change A x = a • x
      rw [ha]
      rfl
    · change B x = b • x
      rw [hb]
      rfl
  have hP_snd : ∀ y : H, P (WithLp.toLp 2 (0, y)) = WithLp.toLp 2 (-(b • y), a • y) := by
    intro y
    have hy : WithLp.toLp 2 (0, y) = J_lp (ι₁ y) := lp_eq (by simp [J_lp, ι₁]) (by simp [J_lp, ι₁])
    rw [hy, ← hPJ (ι₁ y), hP_fst y]
    exact lp_eq (by simp [J_lp]) (by simp [J_lp])
  have hP_all : ∀ p : E, P p = WithLp.toLp 2 (a • p.fst - b • p.snd, b • p.fst + a • p.snd) := by
    intro p
    have hp : p = ι₁ p.fst + WithLp.toLp 2 (0, p.snd) :=
      lp_eq (by change p.fst = p.fst + 0; rw [add_zero])
        (by change p.snd = 0 + p.snd; rw [zero_add])
    conv_lhs => rw [hp, map_add, hP_fst p.fst, hP_snd p.snd]
    exact lp_eq (by change a • p.fst + -(b • p.snd) = a • p.fst - b • p.snd; rw [sub_eq_add_neg])
      (by change b • p.fst + a • p.snd = b • p.fst + a • p.snd; rfl)
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hPP : P (P (ι₁ x₀)) = P (ι₁ x₀) :=
    W'.starProjection_eq_self_iff.mpr (W'.starProjection_apply_mem _)
  rw [hP_fst x₀, hP_all] at hPP
  have h1 : (a ^ 2 - b ^ 2) • x₀ = a • x₀ := by
    have := congrArg (fun p : E => p.fst) hPP
    change a • (a • x₀) - b • (b • x₀) = a • x₀ at this
    calc
      (a ^ 2 - b ^ 2) • x₀ = a • (a • x₀) - b • (b • x₀) := by
        rw [sub_smul, smul_smul, smul_smul, sq, sq]
      _ = a • x₀ := this
  have h2 : (2 * a * b) • x₀ = b • x₀ := by
    have := congrArg (fun p : E => p.snd) hPP
    change b • (a • x₀) + a • (b • x₀) = b • x₀ at this
    calc
      (2 * a * b) • x₀ = b • (a • x₀) + a • (b • x₀) := by
        rw [smul_smul, smul_smul, ← add_smul]
        congr 1
        ring
      _ = b • x₀ := this
  have ha_eq : a ^ 2 - b ^ 2 = a := smul_left_injective ℝ hx₀ h1
  have hb_eq : 2 * a * b = b := smul_left_injective ℝ hx₀ h2
  have hb0 : b = 0 := by
    by_contra hbne
    have ha_half : a = 1 / 2 := by
      have : (2 * a - 1) * b = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hbne
    rw [ha_half] at ha_eq
    nlinarith [sq_nonneg b]
  have ha01 : a = 0 ∨ a = 1 := by
    have : a * (a - 1) = 0 := by
      rw [hb0] at ha_eq
      linarith
    rcases mul_eq_zero.mp this with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  rcases ha01 with rfl | rfl
  · left
    ext ⟨x, y⟩
    simp only [Submodule.mem_bot, Prod.ext_iff]
    constructor
    · intro hxy
      have hp : WithLp.toLp 2 (x, y) ∈ W' := ⟨(x, y), hxy, rfl⟩
      have hfix := W'.starProjection_eq_self_iff.mpr hp
      change P (WithLp.toLp 2 (x, y)) = WithLp.toLp 2 (x, y) at hfix
      simp only [hP_all, hb0, zero_smul, sub_zero, zero_add] at hfix
      have hx1 : (0 : H) = x := congrArg (fun p : E => p.fst) hfix
      have hy1 : (0 : H) = y := congrArg (fun p : E => p.snd) hfix
      exact ⟨hx1.symm, hy1.symm⟩
    · rintro ⟨rfl, rfl⟩
      exact W.zero_mem
  · right
    ext ⟨x, y⟩
    simp only [Submodule.mem_top, iff_true]
    have hmem : P (WithLp.toLp 2 (x, y)) ∈ W' := W'.starProjection_apply_mem _
    simp only [hP_all, hb0, one_smul, zero_smul, sub_zero, zero_add] at hmem
    rcases hmem with ⟨⟨x', y'⟩, hxy', heq⟩
    have hx' : x' = x := congrArg (fun p : E => p.fst) heq
    have hy' : y' = y := congrArg (fun p : E => p.snd) heq
    rw [← hx', ← hy']
    exact hxy'

private structure HC (H : Type*) where
  re : H
  im : H

private lemma HC.ext {H : Type*} {p q : HC H} (h1 : p.re = q.re) (h2 : p.im = q.im) :
    p = q := by
  cases p; cases q; congr

section HCInstances

variable {H : Type*}

private instance [Add H] : Add (HC H) := ⟨fun p q => ⟨p.re + q.re, p.im + q.im⟩⟩
private instance [Zero H] : Zero (HC H) := ⟨⟨0, 0⟩⟩
private instance [Neg H] : Neg (HC H) := ⟨fun p => ⟨-p.re, -p.im⟩⟩
private instance [Sub H] : Sub (HC H) := ⟨fun p q => ⟨p.re - q.re, p.im - q.im⟩⟩

@[simp] private lemma HC.re_add [Add H] (p q : HC H) : (p + q).re = p.re + q.re := rfl
@[simp] private lemma HC.im_add [Add H] (p q : HC H) : (p + q).im = p.im + q.im := rfl
@[simp] private lemma HC.re_zero [Zero H] : (0 : HC H).re = 0 := rfl
@[simp] private lemma HC.im_zero [Zero H] : (0 : HC H).im = 0 := rfl
@[simp] private lemma HC.re_neg [Neg H] (p : HC H) : (-p).re = -p.re := rfl
@[simp] private lemma HC.im_neg [Neg H] (p : HC H) : (-p).im = -p.im := rfl
@[simp] private lemma HC.re_sub [Sub H] (p q : HC H) : (p - q).re = p.re - q.re := rfl
@[simp] private lemma HC.im_sub [Sub H] (p q : HC H) : (p - q).im = p.im - q.im := rfl

private instance [AddCommGroup H] : AddCommGroup (HC H) where
  add_assoc a b c := by apply HC.ext <;> exact add_assoc _ _ _
  zero_add a := by apply HC.ext <;> exact zero_add _
  add_zero a := by apply HC.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply HC.ext <;> exact neg_add_cancel _
  add_comm a b := by apply HC.ext <;> exact add_comm _ _
  sub_eq_add_neg a b := by apply HC.ext <;> exact sub_eq_add_neg _ _

private instance [AddCommGroup H] [Module ℝ H] : SMul ℂ (HC H) :=
  ⟨fun z p => ⟨z.re • p.re - z.im • p.im, z.im • p.re + z.re • p.im⟩⟩

@[simp] private lemma HC.re_smul [AddCommGroup H] [Module ℝ H] (z : ℂ) (p : HC H) :
    (z • p).re = z.re • p.re - z.im • p.im := rfl
@[simp] private lemma HC.im_smul [AddCommGroup H] [Module ℝ H] (z : ℂ) (p : HC H) :
    (z • p).im = z.im • p.re + z.re • p.im := rfl

private instance [AddCommGroup H] [Module ℝ H] : Module ℂ (HC H) where
  one_smul p := by apply HC.ext <;> simp
  mul_smul z w p := by
    apply HC.ext <;>
      simp [Complex.mul_re, Complex.mul_im, sub_smul, add_smul, smul_smul, smul_sub, smul_add] <;>
      abel
  smul_zero z := by apply HC.ext <;> simp
  smul_add z p q := by apply HC.ext <;> simp [smul_add] <;> abel
  add_smul z w p := by apply HC.ext <;> simp [add_smul] <;> abel
  zero_smul p := by apply HC.ext <;> simp

private instance hcCore [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    InnerProductSpace.Core ℂ (HC H) where
  inner p q := ⟨⟪p.re, q.re⟫_ℝ + ⟪p.im, q.im⟫_ℝ, ⟪p.re, q.im⟫_ℝ - ⟪p.im, q.re⟫_ℝ⟩
  conj_inner_symm p q := by apply Complex.ext <;> simp [real_inner_comm]
  re_inner_nonneg p := by
    change 0 ≤ ⟪p.re, p.re⟫_ℝ + ⟪p.im, p.im⟫_ℝ
    exact add_nonneg real_inner_self_nonneg real_inner_self_nonneg
  definite p hp := by
    have hre : ⟪p.re, p.re⟫_ℝ + ⟪p.im, p.im⟫_ℝ = 0 := congrArg Complex.re hp
    have h1 : ⟪p.re, p.re⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := p.re), real_inner_self_nonneg (x := p.im)]
    have h2 : ⟪p.im, p.im⟫_ℝ = 0 := by
      linarith [real_inner_self_nonneg (x := p.re), real_inner_self_nonneg (x := p.im)]
    exact HC.ext (inner_self_eq_zero.mp h1) (inner_self_eq_zero.mp h2)
  add_left p q r := by apply Complex.ext <;> simp [inner_add_left] <;> ring
  smul_left p q r := by
    apply Complex.ext <;>
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        inner_sub_left, inner_add_left, inner_smul_left] <;>
      ring

private noncomputable instance hcNormed [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    NormedAddCommGroup (HC H) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (HC H) _ _ _ hcCore

private noncomputable instance hcIPS [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    InnerProductSpace ℂ (HC H) :=
  @InnerProductSpace.ofCore ℂ (HC H) _ _ _ hcCore.toCore

private noncomputable instance hcComplete [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : CompleteSpace (HC H) := by
  let e : HC H → WithLp 2 (H × H) := fun p => WithLp.toLp 2 (p.re, p.im)
  have he_iso : Isometry e := by
    refine AddMonoidHomClass.isometry_of_norm
      ({ toFun := e, map_zero' := rfl, map_add' := fun _ _ => rfl } : HC H →+ WithLp 2 (H × H))
      fun p => ?_
    have h1 : ‖p‖ ^ 2 = (hcCore.inner p p).re := norm_sq_eq_re_inner (𝕜 := ℂ) p
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2, h1]
    change ‖p.re‖ ^ 2 + ‖p.im‖ ^ 2 = ⟪p.re, p.re⟫_ℝ + ⟪p.im, p.im⟫_ℝ
    simp
  have he_surj : Function.Surjective e := fun q : WithLp 2 (H × H) =>
    ⟨HC.mk q.fst q.snd, rfl⟩
  exact (he_iso.isUniformInducing.completeSpace_congr he_surj).mpr inferInstance

private lemma hc_norm_sq [NormedAddCommGroup H] [InnerProductSpace ℝ H] (p : HC H) :
    ‖p‖ ^ 2 = ‖p.re‖ ^ 2 + ‖p.im‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
  change (⟪p.re, p.re⟫_ℝ + ⟪p.im, p.im⟫_ℝ) = ‖p.re‖ ^ 2 + ‖p.im‖ ^ 2
  simp

private noncomputable def hcToProd [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    HC H ≃L[ℝ] H × H where
  toFun p := (p.re, p.im)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r p := by
    simp only [← algebraMap_smul ℂ r p, Complex.coe_algebraMap, HC.re_smul, HC.im_smul,
      Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, zero_add]
    rfl
  continuous_toFun := by
    have h1 : ∀ q : HC H, ‖q.re‖ ≤ ‖q‖ := fun q => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hc_norm_sq]
      linarith [sq_nonneg ‖q.im‖]
    have h2 : ∀ q : HC H, ‖q.im‖ ≤ ‖q‖ := fun q => by
      rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), hc_norm_sq]
      linarith [sq_nonneg ‖q.re‖]
    let L1 : HC H →L[ℝ] H :=
      LinearMap.mkContinuous
        { toFun := HC.re, map_add' := fun _ _ => rfl,
          map_smul' := fun r q => by
            simp only [← algebraMap_smul ℂ r q, Complex.coe_algebraMap, HC.re_smul,
              Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero, RingHom.id_apply] }
        1 (fun q => by simpa using h1 q)
    let L2 : HC H →L[ℝ] H :=
      LinearMap.mkContinuous
        { toFun := HC.im, map_add' := fun _ _ => rfl,
          map_smul' := fun r q => by
            simp only [← algebraMap_smul ℂ r q, Complex.coe_algebraMap, HC.im_smul,
              Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add, RingHom.id_apply] }
        1 (fun q => by simpa using h2 q)
    exact L1.continuous.prodMk L2.continuous
  continuous_invFun := by
    have hbd : ∀ q : H × H, ‖(⟨q.1, q.2⟩ : HC H)‖ ≤ ‖q.1‖ + ‖q.2‖ := fun q => by
      rw [← sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _)), hc_norm_sq]
      nlinarith [norm_nonneg q.1, norm_nonneg q.2]
    let L : (H × H) →L[ℝ] HC H :=
      LinearMap.mkContinuous
        { toFun := fun q => ⟨q.1, q.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun r q => by
            apply HC.ext <;>
              (simp only [RingHom.id_apply, ← algebraMap_smul ℂ r (HC.mk q.1 q.2),
                Complex.coe_algebraMap, HC.re_smul, HC.im_smul, Complex.ofReal_re,
                Complex.ofReal_im, zero_smul, sub_zero, zero_add]; rfl) }
        2 (fun q => by
          calc ‖(⟨q.1, q.2⟩ : HC H)‖ ≤ ‖q.1‖ + ‖q.2‖ := hbd q
            _ ≤ 2 * max ‖q.1‖ ‖q.2‖ := by
              linarith [le_max_left ‖q.1‖ ‖q.2‖, le_max_right ‖q.1‖ ‖q.2‖])
    exact L.continuous

private noncomputable def hcLift [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) : HC H →L[ℂ] HC H :=
  LinearMap.mkContinuous
    { toFun := fun p => ⟨S p.re, S p.im⟩
      map_add' := fun _ _ => HC.ext (map_add S _ _) (map_add S _ _)
      map_smul' := fun z p => HC.ext
        (by simp [map_sub, map_smul]) (by simp [map_add, map_smul]) }
    ‖S‖ (fun p => by
      change ‖(⟨S p.re, S p.im⟩ : HC H)‖ ≤ ‖S‖ * ‖p‖
      rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_pow, hc_norm_sq ⟨S p.re, S p.im⟩, hc_norm_sq p]
      have h1 := S.le_opNorm p.re
      have h2 := S.le_opNorm p.im
      nlinarith [norm_nonneg (S p.re), norm_nonneg (S p.im)])

@[simp]
private lemma hcLift_apply [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : H →L[ℝ] H) (p : HC H) : hcLift S p = ⟨S p.re, S p.im⟩ := rfl

end HCInstances

private lemma schur_selfAdjoint
    {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    (ρ : G →* (H ≃ₗᵢ[ℝ] H))
    (hirr_C : ∀ W : Submodule ℝ (H × H), IsClosed (W : Set (H × H)) →
      (∀ p ∈ W, (-p.2, p.1) ∈ W) →
      (∀ g : G, ∀ p ∈ W, (ρ g p.1, ρ g p.2) ∈ W) →
      W = ⊥ ∨ W = ⊤)
    (S : HC H →L[ℂ] HC H) (hS : IsSelfAdjoint S)
    (hS_comm : ∀ g : G, Commute S (hcLift (ρ g).toLinearIsometry.toContinuousLinearMap)) :
    ∃ c : ℝ, S = c • (1 : HC H →L[ℂ] HC H) := by
  have : Nontrivial (HC H) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : H)
    exact ⟨⟨⟨x, 0⟩, 0, fun h => hx (congrArg HC.re h)⟩⟩
  have hne : (spectrum ℝ S).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty S hS
  obtain ⟨c, hc⟩ := hne
  have hsubsing : ∀ x ∈ spectrum ℝ S, ∀ y ∈ spectrum ℝ S, x = y := by
    intro l1 hl1 l2 hl2
    by_contra hne_l
    let δ : ℝ := |l1 - l2| / 3
    have hδ : 0 < δ := by positivity
    let f1 : ℝ → ℝ := fun t => max 0 (1 - |t - l1| / δ)
    let f2 : ℝ → ℝ := fun t => max 0 (1 - |t - l2| / δ)
    have hf1_cont : Continuous f1 :=
      continuous_const.max
        (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
    have hf2_cont : Continuous f2 :=
      continuous_const.max
        (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const δ))
    have hf1_at : f1 l1 = 1 := by simp [f1]
    have hf2_at : f2 l2 = 1 := by simp [f2]
    have hf12 : ∀ t : ℝ, f1 t * f2 t = 0 := by
      intro t
      have htri : |l1 - l2| ≤ |t - l1| + |t - l2| := by
        have := abs_sub_le l1 t l2
        simpa [abs_sub_comm] using this
      by_cases h1 : |t - l1| < δ
      · have h2 : δ ≤ |t - l2| := by
          have hδ_def : δ = |l1 - l2| / 3 := rfl
          linarith
        have hf20 : f2 t = 0 := by
          simp only [f2, max_eq_left_iff]
          have : 1 ≤ |t - l2| / δ := (one_le_div hδ).2 h2
          linarith
        simp [hf20]
      · push Not at h1
        have hf10 : f1 t = 0 := by
          simp only [f1, max_eq_left_iff]
          have : 1 ≤ |t - l1| / δ := (one_le_div hδ).2 h1
          linarith
        simp [hf10]
    let P1 : HC H →L[ℂ] HC H := cfc f1 S
    let P2 : HC H →L[ℂ] HC H := cfc f2 S
    have hP1_ne : P1 ≠ 0 := by
      intro h0
      rw [← cfc_const_zero (R := ℝ) S, cfc_eq_cfc_iff_eqOn (hf := hf1_cont.continuousOn)
        (hg := continuousOn_const) (ha := hS)] at h0
      have := h0 hl1
      simp [hf1_at] at this
    have hP2_ne : P2 ≠ 0 := by
      intro h0
      rw [← cfc_const_zero (R := ℝ) S, cfc_eq_cfc_iff_eqOn (hf := hf2_cont.continuousOn)
        (hg := continuousOn_const) (ha := hS)] at h0
      have := h0 hl2
      simp [hf2_at] at this
    have hP21 : P2 * P1 = 0 := by
      dsimp [P1, P2]
      rw [← cfc_mul f2 f1 S hf2_cont.continuousOn hf1_cont.continuousOn]
      have hmul0 : (fun t => f2 t * f1 t) = fun _ => 0 := funext fun t => by
        rw [mul_comm, hf12 t]
      rw [hmul0, cfc_const_zero]
    let UC : G → HC H →L[ℂ] HC H := fun g =>
      hcLift (ρ g).toLinearIsometry.toContinuousLinearMap
    have hP1_comm : ∀ g : G, Commute P1 (UC g) := fun g => (hS_comm g).cfc_real f1
    let W0 : Submodule ℂ (HC H) := (LinearMap.range P1.toLinearMap).topologicalClosure
    have hW0_coe : (W0 : Set (HC H)) = closure (LinearMap.range P1.toLinearMap : Set (HC H)) :=
      Submodule.topologicalClosure_coe _
    let W : Submodule ℝ (H × H) := (W0.restrictScalars ℝ).map hcToProd.toLinearMap
    have hW_closed : IsClosed (W : Set (H × H)) := by
      have hpre : (W : Set (H × H)) = hcToProd.symm ⁻¹' (W0 : Set (HC H)) := by
        ext q
        simp only [W, SetLike.mem_coe, Submodule.mem_map, Submodule.restrictScalars_mem,
          Set.mem_preimage]
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact hp
        · intro hq
          exact ⟨hcToProd.symm q, hq, hcToProd.apply_symm_apply q⟩
      rw [hpre, hW0_coe]
      exact isClosed_closure.preimage hcToProd.symm.continuous
    have hW_J : ∀ q ∈ W, (-q.2, q.1) ∈ W := by
      rintro q ⟨p, hp, rfl⟩
      refine ⟨Complex.I • p, W0.smul_mem Complex.I hp, ?_⟩
      apply Prod.ext <;> simp [hcToProd]
    have hW_G : ∀ g : G, ∀ q ∈ W, (ρ g q.1, ρ g q.2) ∈ W := by
      rintro g q ⟨p, hp, rfl⟩
      have hpG : UC g p ∈ W0 := by
        have hsub : (UC g) '' (LinearMap.range P1.toLinearMap : Set (HC H)) ⊆
            (LinearMap.range P1.toLinearMap : Set (HC H)) := by
          rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
          refine ⟨UC g x, ?_⟩
          change (P1 * UC g) x = (UC g * P1) x
          rw [(hP1_comm g).eq]
        have hcl : (UC g) '' closure (LinearMap.range P1.toLinearMap : Set (HC H)) ⊆
            closure ((UC g) '' (LinearMap.range P1.toLinearMap : Set (HC H))) :=
          image_closure_subset_closure_image (UC g).continuous
        change (UC g) p ∈ (W0 : Set (HC H))
        rw [hW0_coe]
        exact closure_minimal (hsub.trans subset_closure) isClosed_closure
          (hcl ⟨p, by rwa [← hW0_coe], rfl⟩)
      exact ⟨UC g p, hpG, rfl⟩
    rcases hirr_C W hW_closed hW_J hW_G with hbot | htop
    · apply hP1_ne
      ext p
      have hpW : hcToProd (P1 p) ∈ W :=
        ⟨P1 p, Submodule.le_topologicalClosure _ ⟨p, rfl⟩, rfl⟩
      have h0 : hcToProd (P1 p) = 0 := by
        rw [hbot] at hpW
        exact hpW
      exact hcToProd.injective (by simpa using h0)
    · apply hP2_ne
      have hW0_top : (W0 : Set (HC H)) = Set.univ := by
        ext p
        simp only [SetLike.mem_coe, Set.mem_univ, iff_true]
        have hpW : hcToProd p ∈ W := by rw [htop]; trivial
        rcases hpW with ⟨p', hp', heq⟩
        rwa [hcToProd.injective heq] at hp'
      have hdense : Dense (LinearMap.range P1.toLinearMap : Set (HC H)) := by
        rw [Dense, ← hW0_coe, hW0_top]
        intro x
        trivial
      ext p
      have hP2_zero_on : ∀ y ∈ (LinearMap.range P1.toLinearMap : Set (HC H)), P2 y = 0 := by
        rintro _ ⟨x, rfl⟩
        change (P2 * P1) x = 0
        rw [hP21, zero_apply]
      exact congrFun (Continuous.ext_on hdense P2.continuous continuous_zero hP2_zero_on) p
  have hspec_eq : (spectrum ℝ S).EqOn (fun t => t - c) (fun _ => 0) := by
    intro t ht
    dsimp only
    rw [hsubsing t ht c hc, sub_self]
  have hcfc0 : cfc (fun t : ℝ => t - c) S = 0 := by
    rw [← cfc_const_zero (R := ℝ) S, cfc_eq_cfc_iff_eqOn (f := fun t => t - c) (g := fun _ => 0)
      (hf := (continuous_id.sub continuous_const).continuousOn)
      (hg := continuousOn_const) (ha := hS)]
    exact hspec_eq
  have hcfc_eval : cfc (fun t : ℝ => t - c) S = S - c • (1 : HC H →L[ℂ] HC H) := by
    rw [cfc_sub (fun t : ℝ => t) (fun _ => c) S continuousOn_id continuousOn_const,
      cfc_id' ℝ S, cfc_const c S]
    simp [Algebra.algebraMap_eq_smul_one]
  exact ⟨c, sub_eq_zero.mp (hcfc_eval.symm.trans hcfc0)⟩

private lemma forward_dir
    {G H : Type*} [Group G]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (ρ : G →* (H ≃ₗᵢ[ℝ] H))
    (hirr_C : ∀ W : Submodule ℝ (H × H), IsClosed (W : Set (H × H)) →
      (∀ p ∈ W, (-p.2, p.1) ∈ W) →
      (∀ g : G, ∀ p ∈ W, (ρ g p.1, ρ g p.2) ∈ W) →
      W = ⊥ ∨ W = ⊤) :
    ∀ T : H →L[ℝ] H, (∀ g : G, ∀ x : H, T (ρ g x) = ρ g (T x)) →
      ∃ c : ℝ, T = c • ContinuousLinearMap.id ℝ H := by
  intro T hT_comm
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · refine ⟨0, ?_⟩
    ext x
    simp [Subsingleton.elim x 0]
  let TC : HC H →L[ℂ] HC H := hcLift T
  let UC : G → HC H →L[ℂ] HC H := fun g =>
    hcLift (ρ g).toLinearIsometry.toContinuousLinearMap
  have hUC_star : ∀ g : G, star (UC g) = UC g⁻¹ := fun g => by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm]
    refine (ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun p q => ?_
    simp only [UC, hcLift_apply]
    apply Complex.ext
    · change ⟪(ρ g⁻¹).toLinearIsometry.toContinuousLinearMap p.re, q.re⟫_ℝ +
          ⟪(ρ g⁻¹).toLinearIsometry.toContinuousLinearMap p.im, q.im⟫_ℝ =
        ⟪p.re, (ρ g).toLinearIsometry.toContinuousLinearMap q.re⟫_ℝ +
          ⟪p.im, (ρ g).toLinearIsometry.toContinuousLinearMap q.im⟫_ℝ
      have hre : ⟪ρ g⁻¹ p.re, q.re⟫_ℝ = ⟪p.re, ρ g q.re⟫_ℝ := by
        simpa using ((ρ g).inner_map_map (ρ g⁻¹ p.re) q.re).symm
      have him : ⟪ρ g⁻¹ p.im, q.im⟫_ℝ = ⟪p.im, ρ g q.im⟫_ℝ := by
        simpa using ((ρ g).inner_map_map (ρ g⁻¹ p.im) q.im).symm
      simpa using congrArg₂ (· + ·) hre him
    · change ⟪(ρ g⁻¹).toLinearIsometry.toContinuousLinearMap p.re, q.im⟫_ℝ -
          ⟪(ρ g⁻¹).toLinearIsometry.toContinuousLinearMap p.im, q.re⟫_ℝ =
        ⟪p.re, (ρ g).toLinearIsometry.toContinuousLinearMap q.im⟫_ℝ -
          ⟪p.im, (ρ g).toLinearIsometry.toContinuousLinearMap q.re⟫_ℝ
      have h1 : ⟪ρ g⁻¹ p.re, q.im⟫_ℝ = ⟪p.re, ρ g q.im⟫_ℝ := by
        simpa using ((ρ g).inner_map_map (ρ g⁻¹ p.re) q.im).symm
      have h2 : ⟪ρ g⁻¹ p.im, q.re⟫_ℝ = ⟪p.im, ρ g q.re⟫_ℝ := by
        simpa using ((ρ g).inner_map_map (ρ g⁻¹ p.im) q.re).symm
      simpa using congrArg₂ (· - ·) h1 h2
  have hTC_comm : ∀ g : G, Commute TC (UC g) := fun g => by
    ext p
    exact HC.ext (by simp [TC, UC, hT_comm]) (by simp [TC, UC, hT_comm])
  have hTC_star_comm : ∀ g : G, Commute (star TC) (UC g) := fun g => by
    have h1 := congrArg star (hTC_comm g⁻¹).eq
    change star TC * UC g = UC g * star TC
    simpa [star_mul, hUC_star] using h1.symm
  let A : HC H →L[ℂ] HC H := ((1 / 2 : ℝ) : ℂ) • (TC + star TC)
  let B : HC H →L[ℂ] HC H := (-(Complex.I / 2)) • (TC - star TC)
  have hA_sa : IsSelfAdjoint A := by
    change star A = A
    simp only [A, star_smul, star_add, star_star, Complex.star_def, Complex.conj_ofReal]
    rw [add_comm]
  have hB_sa : IsSelfAdjoint B := by
    change star B = B
    simp only [B, star_smul, star_sub, star_star, Complex.star_def, map_neg, map_div₀,
      Complex.conj_I, map_ofNat]
    ext p
    simp only [smul_apply, sub_apply]
    rw [← neg_div, neg_neg, ← neg_sub (TC p) ((star TC) p), smul_neg, ← neg_smul]
  have hA_comm : ∀ g : G, Commute A (UC g) := fun g => by
    dsimp [A]
    exact ((hTC_comm g).add_left (hTC_star_comm g)).smul_left _
  have hB_comm : ∀ g : G, Commute B (UC g) := fun g => by
    dsimp [B]
    exact ((hTC_comm g).sub_left (hTC_star_comm g)).smul_left _
  obtain ⟨c1, hc1⟩ := schur_selfAdjoint ρ hirr_C A hA_sa hA_comm
  obtain ⟨c2, hc2⟩ := schur_selfAdjoint ρ hirr_C B hB_sa hB_comm
  have hTC_decomp : TC = A + Complex.I • B := by
    dsimp [A, B]
    ext p
    simp only [add_apply, smul_apply]
    rw [← smul_assoc, smul_eq_mul]
    have hI : Complex.I * -(Complex.I / 2) = (1 / 2 : ℂ) := by
      calc Complex.I * -(Complex.I / 2) = -(Complex.I ^ 2) / 2 := by ring
        _ = 1 / 2 := by rw [Complex.I_sq]; norm_num
    rw [hI]
    apply HC.ext <;> simp <;> module
  have hTC_scal : TC = (c1 + Complex.I * c2) • (1 : HC H →L[ℂ] HC H) := by
    rw [hTC_decomp, hc1, hc2]
    ext p
    simp [add_smul, mul_smul]
  refine ⟨c1, ?_⟩
  ext x
  have hx := congrArg (fun S : HC H →L[ℂ] HC H => (S ⟨x, 0⟩).re) hTC_scal
  simpa [TC] using hx

theorem OMA.solution : type_of% @OMA.S_mo_203584.main := by
  intro G H _ _ _ _ ρ _
  constructor
  · exact forward_dir ρ
  · exact backward_dir ρ
